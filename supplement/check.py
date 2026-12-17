"""Finite cross-check. Solve the four scalar polynomials from the actual linear list equations.

Python 3.9+ and the standard library. Work only at constrained K addresses.
The E-valued polynomial has four K coordinates at these addresses. No p^16-bit
matrix is materialized. The test never imposes the desired reflection equality.
"""
from itertools import product
from math import isqrt

def echelon(p, rows, n):
    pivots = {}
    for row in rows:
        v = list(row)
        for k in range(n):
            if not v[k]:
                continue
            if k not in pivots:
                s = pow(v[k], -1, p)
                pivots[k] = [(s * x) % p for x in v]
                break
            a = v[k]
            v = [(x - a*y) % p for x, y in zip(v, pivots[k])]
        else:
            assert not any(v), "inconsistent linear equations"
    return pivots

def lane(p, r, s, horizontal):
    assert all(p % i for i in range(2, isqrt(p)+1)) and p > 8*r*s+8
    # K = F_p[t] / (t^2 - w), conjugation negates t.
    w = next(i for i in range(2,p) if pow(i, (p-1)//2, p) == p-1)
    def step(i):
        return (-1)**i * (2*i+3) % p
    grid = {(i,j): (step(j),step(i)) for i in range(r) for j in range(s)}
    points = set(grid.values())
    assert len(points) == r*s
    def mirror(z, b):
        x,y = z
        return ((2*b-x)%p,y) if horizontal else (x,(2*b-y)%p)
    axes = [{(b%p,i) if horizontal else (i,b%p) for i in range(p)} for b in (-1,1)]
    pads = []
    for axis,b in zip(axes, (-1,1)):
        orbit = points | {mirror(z,b) for z in points}
        pads.append(set(sorted(axis-orbit)[:p-len(orbit)]))
        assert len(pads[-1]) + len(orbit) == p
    # Both scalar polynomials have p coefficient pairs. Build evaluation
    # functionals for their two F_p coordinates by multiplying powers of z.
    n = 4*p
    dim = r if horizontal else s
    def functional(z, component, im):
        x,y = z
        a,b = 1,0
        out = [0]*(n+dim)
        for k in range(2*p*component, 2*p*(component+1), 2):
            out[k:k+2] = (b,a) if im else (a,b*w%p)
            a,b = (a*x+w*b*y)%p,(a*y+b*x)%p
        return out

    eqs = []
    for h,axis in enumerate(axes):
        eqs.extend(functional(z,h,1) for z in sorted(axis))
    for z in sorted(points):
        eqs.extend(functional(z,h,1) for h in (0,1))
        eqs.append([(x-y)%p for x,y in zip(functional(z,0,0),functional(z,1,0))])
    # Missing zero constraints should expose spurious degrees of freedom.
    raw = n - len(echelon(p,eqs,n))
    assert raw > dim
    for h,pad in enumerate(pads):
        eqs.extend(functional(z,h,0) for z in sorted(pad))
    rank = len(echelon(p,eqs,n))
    assert n-rank == dim
    # Prescribe only the first value of each row (column) as an independent RHS.
    for i in range(dim):
        e = functional(grid[i,0] if horizontal else grid[0,i],0,0)
        e[n+i] = 1
        eqs.append(e)
    a = echelon(p,eqs,n)
    assert len(a) == n
    sol = [[0]*dim for _ in range(n)]
    for k in reversed(range(n)):
        for h in range(dim):
            sol[k][h] = (a[k][n+h]-sum(a[k][j]*sol[j][h] for j in range(k+1,n)))%p
    for row in eqs:
        for h in range(dim):
            assert sum(row[k]*sol[k][h] for k in range(n))%p == row[n+h]
    # Check all predicted evaluations of this basis, including the unused addresses.
    def ev(z, c, h):
        x,y = z
        a,b = 0,0
        for k in reversed(range(2*p*c,2*p*(c+1),2)):
            a,b = (a*x+w*b*y+sol[k][h])%p,(a*y+b*x+sol[k+1][h])%p
        return a,b
    for h,c in product(range(dim),range(2)):
        for (i,j),z in grid.items():
            assert ev(z,c,h) == (int((i if horizontal else j)==h),0)
        for z in product(range(p), repeat=2):
            x,y = ev(z,c,h)
            assert ev(mirror(z,2*c-1),c,h) == (x,-y%p)
    return raw, n-rank

def tables(r, s):
    # After elimination every coefficient vector is uniquely indexed by
    # its row and column labels. Enumerate mixed zero patterns as well.
    labels = []
    for u,v in product(product(range(3),repeat=r),product(range(4),repeat=s)):
        labels.append((u,v))
    clauses = list(product(product(range(r),range(2)),repeat=3))
    cells = {}
    for clause in clauses:
        for i in range(r):
            allowed = {(0,0)}
            for b,a in product(range(2),range(3)):
                if any(t==i and sign==b for t,sign in clause[:a]):
                    continue
                if clause[a][0] == i and clause[a][1] != b:
                    continue
                allowed.add((b+1,a+1))
            assert 2 <= len(allowed) <= 7
            cells[i,clause] = allowed
    count = total = unsat = masks = 0
    for f in product(clauses, repeat=s):
        count += 1
        models = {x for x in product(range(2),repeat=r)
                  if all(any(x[i]==sign for i,sign in c) for c in f)}
        before = [(u,v) for u,v in labels if all(
            (u[i],v[j]) in cells[i,f[j]] for i,j in product(range(r),range(s)))]
        after = [(u,v) for u,v in before if (u[0],v[0]) != (0,0)]
        assert len(before) == len(models)+1 and len(after) == len(models)
        assert {tuple(b-1 for b in u) for u,v in after} == models
        assert ((0,)*r,(0,)*s) in before
        if f[0][0] == f[0][1] == f[0][2] and f[0][0][1] == 1:
            for x in product(range(2),repeat=r):
                observed = sum(all(x[i] or (u[i],v[0]) != (2,1) for i in range(r))
                               for u,v in after)
                expected = sum(all(a<=b for a,b in zip(y,x)) for y in models)
                assert observed == expected
                masks += 1
        total += len(models)
        unsat += int(not models)
    return count,total,unsat,masks

def main():
    if not __debug__:
        raise SystemExit('Do not disable assertions.')
    print('p rows columns | nullity without and with axis zeros | formulas models unsatisfiable masks')
    totals = [0]*4
    for r,s,p in [(1,1,17),(1,2,29),(2,1,29),(2,2,41)]:
        raw,dim = map(sum,zip(lane(p,r,s,True),lane(p,r,s,False)))
        assert dim == r+s
        t = tables(r,s)
        totals = [a+b for a,b in zip(totals,t)]
        print(p,r,s,'|',raw,dim,'|',*t)
    print('Total', *totals)
    assert totals[0] == 8+8**2+64+64**2
    # Negative controls. The tautology with repeated x has two
    # models. Counting arbitrary true slots gives a different answer.
    clause = ((0,1),(0,0),(0,1))
    selected = [(bit,a) for bit,a in product(range(2),range(3)) if clause[a][1] == bit]
    first = [(b,a) for b,a in selected if not any(c==b for _,c in clause[:a])]
    assert len(selected) == 3 and first == [(0,1),(1,0)]
    print('True slots versus first true slots',len(selected),len(first))
    # Independent exhaustive control for the degree-raising bijection.
    # Over F_5 enumerate every choice of a list containing zero at
    # addresses 0 and 1. Address 2 must initially be free.
    p = 5
    def word(f,z):
        return sum(t*z**j for j,t in enumerate(f))%p
    small = list(product(range(p),repeat=2))
    large = list(product(range(p),repeat=3))
    lifts = 0
    for x,y in product(range(1,1<<p,2),repeat=2):
        raw = [{k for k in range(p) if m>>k&1} for m in (x,y)]
        for delete in (False,True):
            t = [raw[0] - ({0} if delete else set()),raw[1]]
            raised = [{v*(z-2)%p for v in row} for z,row in enumerate(t)] + [{0}]
            old = {(-2*b%p,(b-2*c)%p,c) for b,c in small
                   if all(word((b,c),z) in row for z,row in enumerate(t))}
            new = {f for f in large if all(word(f,z) in row for z,row in enumerate(raised))}
            assert old == new
            lifts += 1
    print('Degree lifts including deletions',lifts)
    print('All checks passed.')

if __name__ == '__main__':
    main()
