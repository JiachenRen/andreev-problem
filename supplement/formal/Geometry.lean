import Reflect

open Finset
noncomputable section
namespace Andreev

variable {K : Type} [Field K] {p n m : ℕ}

theorem cast_small [CharP K p] {a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (a : K) = b) : a = b := by
  have e := (CharP.natCast_eq_natCast K p).mp h
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using e

def step (K : Type) [Field K] (k : ℕ) : K := (-1 : K)^k * ↑(2*k+3 : ℕ)
def shift (K : Type) [Field K] (b : Bool) : K := if b then 1 else -1

theorem signs (K : Type) [Field K] (k : ℕ) :
    (-1 : K)^k = 1 ∨ (-1 : K)^k = -1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    rcases ih with a|a <;> simp [a]

theorem step_next (K : Type) [Field K] (k : ℕ) :
    ∃ b, step K (k+1) = 2 * shift K b - step K k := by
  unfold step
  rw [pow_succ]
  rcases signs K k with h|h
  · refine ⟨false, ?_⟩
    simp [shift,h]
    ring
  · refine ⟨true, ?_⟩
    simp [shift,h]
    ring

theorem step_inj [CharP K p] (size : 4*n + 6 < p) :
    Function.Injective (fun i : Fin (n+1) => step K i.val) := by
  intro i j eq
  have a : 2*i.val+3 < p := by omega
  have b : 2*j.val+3 < p := by omega
  have bad : (↑(2*i.val+3 : ℕ) : K) ≠ -↑(2*j.val+3 : ℕ) := by
    intro e
    have hh : (↑((2*i.val+3)+(2*j.val+3) : ℕ) : K) = (↑(0 : ℕ) : K) := by
      rw [Nat.cast_add,e,neg_add_cancel,Nat.cast_zero]
    have := cast_small (p := p) (by omega) (by omega) hh
    omega
  apply Fin.ext
  change step K i.val = step K j.val at eq
  unfold step at eq
  have heq : (↑(2*i.val+3 : ℕ) : K) = ↑(2*j.val+3 : ℕ) := by
    rcases signs K i.val with x|x <;> rcases signs K j.val with y|y <;>
      simp only [x,y,one_mul,neg_mul,neg_inj] at eq
    · exact eq
    · exact (bad eq).elim
    · exact (bad (neg_eq_iff_eq_neg.mp eq)).elim
    exact eq
  have := cast_small a b heq
  omega

@[simp] theorem map_step (σ : K →+* K) (i : ℕ) : σ (step K i) = step K i := by
  simp only [step, map_mul, map_pow, map_neg, map_one, map_natCast]
@[simp] theorem map_shift (σ : K →+* K) (b : Bool) : σ (shift K b) = shift K b := by
  cases b <;> simp [shift]

structure Plane (K : Type) [Field K] (p : ℕ) where
  big : 3 < p
  σ : K →+* K
  twice : Function.Involutive σ
  t : K
  ne : t ≠ 0
  neg : σ t = -t

abbrev Idx (n : ℕ) := Fin (n+1)

/-- Two mirrors carry one independent value along each row. -/
structure Lane (K : Type) [Field K] (p : ℕ) (σ : K →+* K) (n m : ℕ)
    (g : Idx n → Idx m → K) where
  mir : Bool → Mirror K p σ
  readRow : K → Idx n
  read_grid : ∀ i j, readRow (g i j) = i
  stable : ∀ b z, readRow ((mir b).r z) = readRow z
  link : ∀ i (j : Fin m), ∃ b, (mir b).r (g i j.castSucc) = g i j.succ

namespace Plane
variable [CharP K p] (F : Plane K p)

include F in
theorem two : (2 : K) ≠ 0 := by
  have h := F.big
  intro he
  have := cast_small (K := K) (a := 2) (b := 0) (p := p) (by omega) (by omega)
    (by simpa only [Nat.cast_ofNat, Nat.cast_zero] using he)
  omega

def grid (i : Idx n) (j : Idx m) : K := step K j + F.t * step K i

def hor (b : Bool) : Mirror K p F.σ where
  pos := by have := F.big; omega
  r z := 2 * shift K b - F.σ z
  inv z := by simp [map_ofNat, F.twice z]
  affine := ⟨-1,2*shift K b, fun z => by ring⟩
  axis := open scoped Classical in
    univ.image (fun a : Fin p => shift K b + F.t * a.val)
  size := by
    classical
    rw [card_image_of_injective,card_univ,Fintype.card_fin]
    intro i j e
    exact Fin.ext (cast_small i.isLt j.isLt (mul_left_cancel₀ F.ne (add_left_cancel e)))
  fixed := by
    classical
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    simp only [map_add,map_shift,map_mul,F.neg,map_natCast]
    ring

def ver (b : Bool) : Mirror K p F.σ where
  pos := by have := F.big; omega
  r z := F.σ z + F.t * (2 * shift K b)
  inv z := by simp [map_ofNat, F.twice z,F.neg]
  affine := ⟨1,F.t*(2*shift K b), fun z => by ring⟩
  axis := open scoped Classical in
    univ.image (fun a : Fin p => (a.val : K) + F.t * shift K b)
  size := by
    classical
    rw [card_image_of_injective,card_univ,Fintype.card_fin]
    intro i j e
    exact Fin.ext (cast_small i.isLt j.isLt (add_right_cancel e))
  fixed := by
    classical
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    simp only [map_add,map_shift,map_mul,F.neg,map_natCast]
    ring

def rows (h : 4*n+6 < p) : Lane K p F.σ n m F.grid where
  mir := F.hor
  readRow z := Function.invFun (fun i : Idx n => step K i) ((z - F.σ z) / (2*F.t))
  read_grid i j := by
    have e : (F.grid i j - F.σ (F.grid i j)) / (2*F.t) = step K i := by
      rw [div_eq_iff (mul_ne_zero F.two F.ne)]
      simp only [grid,map_step,map_add,map_mul,F.neg]
      ring
    dsimp only
    rw [e]
    exact Function.leftInverse_invFun (step_inj h) i
  stable b z := by
    simp only [hor,map_sub,map_mul,map_ofNat,map_shift,F.twice z]
    congr 2
    ring
  link i j := by
    obtain ⟨b,hb⟩ := step_next K j.val
    refine ⟨b, ?_⟩
    simp only [hor,grid,Fin.coe_castSucc,Fin.val_succ,hb,map_step,map_add,map_mul,F.neg]
    ring

def cols (h : 4*m+6 < p) : Lane K p F.σ m n (fun j i => F.grid i j) where
  mir := F.ver
  readRow z := Function.invFun (fun j : Idx m => step K j) ((z + F.σ z) / 2)
  read_grid j i := by
    have e : (F.grid i j + F.σ (F.grid i j)) / 2 = step K j := by
      rw [div_eq_iff F.two]
      simp only [grid,map_step,map_add,map_mul,F.neg]
      ring
    dsimp only
    rw [e]
    exact Function.leftInverse_invFun (step_inj h) j
  stable b z := by
    simp only [ver,map_add,map_mul,map_ofNat,map_shift,F.neg,F.twice z]
    congr 2
    ring
  link j i := by
    obtain ⟨b,hb⟩ := step_next K i.val
    refine ⟨b, ?_⟩
    simp only [ver,grid,Fin.coe_castSucc,Fin.val_succ,hb,map_step,map_add,map_mul,F.neg]
    ring
end Plane
end Andreev
