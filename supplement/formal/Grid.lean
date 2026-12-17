import Geometry
open Finset
noncomputable section
open scoped Classical
namespace Andreev
variable {K : Type} [Field K] {p n m : ℕ} {σ : K →+* K}
  {g : Idx n → Idx m → K}

def sites (g : Idx n → Idx m → K) : Finset K :=
  univ.image fun ij : Idx n × Idx m => g ij.1 ij.2

omit [Field K] in
theorem sites_small (g : Idx n → Idx m → K) :
    (sites g).card ≤ (n+1)*(m+1) := by
  unfold sites
  refine card_image_le.trans ?_
  simp [Idx]

namespace Lane
variable (L : Lane K p σ n m g)
def pad (h : 2*((n+1)*(m+1)) ≤ p) (b : Bool) :=
  Classical.choice ((L.mir b).pad_exists (sites g)
    ((Nat.mul_le_mul_left _ (sites_small g)).trans h))

variable (h : 2*((n+1)*(m+1)) ≤ p)

/-- Unary restrictions on two coordinates at this one address. -/
def test (z : K) (v : Bool → K) :=
  ∀ b, (z ∈ (L.mir b).axis → σ (v b) = v b) ∧
    (z ∈ (L.pad h b).nodes → z ∉ (L.mir b).orbit (sites g) → v b = 0)

def showAt (u : Bool → Word K p) (z : K) := fun b => ev (u b) z

def reg (u : Bool → Word K p) (i : Idx n) := ev (u false) (g i 0)

theorem legal {u : Bool → Word K p} (ok : ∀ z, L.test h z (showAt u z)) (b : Bool) :
    (L.pad h b).Legal (u b) :=
  ⟨fun x => (ok x b).1, fun x => (ok x b).2⟩

theorem propagate {u : Bool → Word K p} (ok : ∀ z, L.test h z (showAt u z))
    (dup : ∀ i j b, ev (u b) (g i j) = ev (u false) (g i j))
    (real : ∀ i j, σ (ev (u false) (g i j)) = ev (u false) (g i j))
    (i : Idx n) (j : Idx m) (b : Bool) :
    ev (u b) (g i j) = reg (g := g) u i := by
  rw [dup]
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    obtain ⟨a,ha⟩ := L.link i j
    rw [← dup i j.succ a, ← ha,(L.pad h a).prop (L.legal h ok a),dup,real,ih]

theorem identify {u v : Bool → Word K p}
    (hu : ∀ z, L.test h z (showAt u z)) (hv : ∀ z, L.test h z (showAt v z))
    (e : ∀ i j b, ev (u b) (g i j) = ev (v b) (g i j)) : u = v := by
  funext b
  apply (L.pad h b).unique (L.legal h hu b) (L.legal h hv b)
  intro x hx
  obtain ⟨ij,_,rfl⟩ := mem_image.mp hx
  exact e _ _ _

theorem supply [Fintype K] (a : Idx n → K) (ha : ∀ i, σ (a i) = a i) :
    ∃ u : Bool → Word K p, (∀ z, L.test h z (showAt u z)) ∧
      ∀ i j b, ev (u b) (g i j) = a i := by
  have he := fun b => (L.pad h b).extend (fun z => a (L.readRow z))
    (by intro z; simp only [L.stable,ha])
  choose u hu using he
  refine ⟨u, fun z b => ⟨fun hx => (hu b).1.1 z hx,(hu b).1.2 z⟩, ?_⟩
  intro i j b
  have hg : g i j ∈ sites g := mem_image.mpr ⟨(i,j), mem_univ _,rfl⟩
  exact ((hu b).2 _ hg).trans (congrArg a (L.read_grid i j))
end Lane

abbrev Pair (K : Type) (n m : ℕ) := (Idx n → K) × (Idx m → K)
abbrev Relation (K : Type) (n m : ℕ) := Idx n → Idx m → K → K → Prop
def Solution (σ : K →+* K) (C : Relation K n m) (u : Pair K n m) :=
  (∀ i, σ (u.1 i) = u.1 i) ∧ (∀ j, σ (u.2 j) = u.2 j) ∧
  ∀ i j, C i j (u.1 i) (u.2 j)

structure Board (K : Type) [Field K] (p n m : ℕ) (σ : K →+* K) where
  atCell : Idx n → Idx m → K
  row : Lane K p σ n m atCell
  col : Lane K p σ m n (fun j i => atCell i j)
  size : 2*((n+1)*(m+1)) ≤ p

abbrev Ports (K : Type) := Bool → Bool → K
abbrev Four (K : Type) (p : ℕ) := Bool → Bool → Word K p

def values (w : Four K p) (z : K) : Ports K := fun a => Lane.showAt (w a) z

def same (σ : K →+* K) (v : Bool → K) :=
  (∀ b, v b = v false) ∧ σ (v false) = v false

namespace Board
variable (B : Board K p n m σ) (C : Relation K n m)

def size' : 2*((m+1)*(n+1)) ≤ p := by rw [Nat.mul_comm (m+1)]; exact B.size

def rule (z : K) (v : Ports K) :=
  B.row.test B.size z (v false) ∧ B.col.test B.size' z (v true) ∧
  ∀ i j, B.atCell i j = z → same σ (v false) ∧ same σ (v true) ∧
    C i j (v false false) (v true false)

def read (u : Four K p) : Pair K n m :=
  (fun i => ev (u false false) (B.atCell i 0),
   fun j => ev (u true false) (B.atCell 0 j))

def Good (u : Four K p) := ∀ z, B.rule C z (values u z)

theorem decode {u} (h : B.Good C u) :
    (∀ i j b, ev (u false b) (B.atCell i j) = (B.read u).1 i) ∧
    (∀ i j b, ev (u true b) (B.atCell i j) = (B.read u).2 j) := by
  have hc := fun i j => (h _).2.2 i j rfl
  refine ⟨B.row.propagate B.size (fun z => (h z).1)
    (fun i j => (hc i j).1.1) (fun i j => (hc i j).1.2), ?_⟩
  exact fun i j => B.col.propagate B.size' (fun z => (h z).2.1)
    (fun j i => (hc i j).2.1.1) (fun j i => (hc i j).2.1.2) j i

theorem sound {u} (h : B.Good C u) : Solution σ C (B.read u) := by
  have hc := fun i j => (h _).2.2 i j rfl
  refine ⟨fun i => (hc i 0).1.2,fun j => (hc 0 j).2.1.2,fun i j => ?_⟩
  rw [← (B.decode C h).1 i j false, ← (B.decode C h).2 i j false]
  exact (hc i j).2.2

theorem inject {u v} (hu : B.Good C u) (hv : B.Good C v) (e : B.read u = B.read v) :
    u = v := by
  funext a
  cases a
  · apply B.row.identify B.size (fun z => (hu z).1) (fun z => (hv z).1)
    intro i j b
    rw [(B.decode C hu).1, (B.decode C hv).1,e]
  apply B.col.identify B.size' (fun z => (hu z).2.1) (fun z => (hv z).2.1)
  intro j i b
  exact ((B.decode C hu).2 i j b).trans
    ((congrArg (fun x : Pair K n m => x.2 j) e).trans ((B.decode C hv).2 i j b).symm)

theorem complete [Fintype K] {a} (ha : Solution σ C a) :
    ∃ u, B.Good C u ∧ B.read u = a := by
  obtain ⟨r,hr,er⟩ := B.row.supply B.size a.1 ha.1
  obtain ⟨c,hc,ec⟩ := B.col.supply B.size' a.2 ha.2.1
  let u : Four K p := fun b => if b then c else r
  refine ⟨u,fun z => ⟨hr z,hc z,?_⟩,Prod.ext (funext fun i => er i 0 false)
    (funext fun j => ec j 0 false)⟩
  intro i j eq
  subst z
  have ee : ∀ b, ev (c b) (B.atCell i j) = a.2 j := ec j i
  change same σ (Lane.showAt r _) ∧ same σ (Lane.showAt c _) ∧
    C i j (ev (r false) (B.atCell i j)) (ev (c false) (B.atCell i j))
  simp only [same,Lane.showAt,er,ee,ha.1,ha.2.1]
  exact ⟨⟨fun _ => trivial, trivial⟩,⟨fun _ => trivial, trivial⟩,ha.2.2 i j⟩

end Board
end Andreev
