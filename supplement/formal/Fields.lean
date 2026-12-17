import Grid
import Mathlib.NumberTheory.Bertrand

open Polynomial Finset
noncomputable section
open scoped Classical
namespace Andreev

variable {p n m : ℕ}

theorem plane_exists (K : Type) [Field K] [Fintype K]
    [Fact p.Prime] [CharP K p] (hp : 3 < p) (h : Fintype.card K = p^2) :
    Nonempty (Plane K p) := by
  let σ := frobenius K p
  have invol : Function.Involutive σ := by
    intro x
    change (x ^ p) ^ p = x
    rw [← pow_mul, ← sq, ← h, FiniteField.pow_card]
  have nonid : ∃ x, σ x ≠ x := by
    by_contra! hh
    let f := (X ^ p - X : K[X])
    have hp' : 1 < p := by omega
    have hz : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hp'
    have hsub : univ ⊆ f.roots.toFinset := by
      intro a _
      rw [Multiset.mem_toFinset,mem_roots hz,IsRoot.def]
      simp only [f,eval_sub,eval_pow,eval_X]
      exact sub_eq_zero.mpr (hh a)
    have hle := (card_le_card hsub).trans (f.roots.toFinset_card_le.trans (card_roots' f))
    rw [card_univ,h,show f.natDegree = p from FiniteField.X_pow_card_sub_X_natDegree_eq K hp'] at hle
    nlinarith
  obtain ⟨x,hx⟩ := nonid
  exact ⟨⟨hp,σ,invol,σ x - x,sub_ne_zero.mpr hx,by rw [map_sub,invol x,neg_sub]⟩⟩

theorem power_div (A : Type) [CommRing A] (x : A) (q k : ℕ) :
    x^q - x ∣ x^(q^k) - x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := ih.trans (sub_dvd_pow_sub_pow (x^(q^k)) x q)
    rw [pow_succ, pow_mul]
    simpa only [sub_add_sub_cancel] using dvd_add e (dvd_refl (x^q-x))

def embed (p : ℕ) [Fact p.Prime] : GaloisField p 2 →ₐ[ZMod p] GaloisField p 8 := by
  have hs := GaloisField.splits_X_pow_card_sub_X p (K := GaloisField p 8)
  rw [GaloisField.card p 8 (by decide)] at hs
  have h1 : 1 < p^8 := (Fact.out : Nat.Prime p).one_lt.trans_le (Nat.le_self_pow (by decide) _)
  have hd := power_div (ZMod p)[X] X (p^2) 4
  rw [← pow_mul,show 2*4 = 8 by rfl] at hd
  exact IsSplittingField.lift (GaloisField p 2) (X^p^2-X)
    (splits_of_splits_of_dvd _ (FiniteField.X_pow_card_sub_X_ne_zero _ h1) hs hd)

theorem coordinates (K E : Type) [Field K] [Fintype K] [Field E] [Fintype E]
    [Algebra K E] (hk : Fintype.card K = p^2) (he : Fintype.card E = p^8) (hp : 3 < p) :
    Nonempty (E ≃ₗ[K] Ports K) := by
  haveI : FiniteDimensional K E := by infer_instance
  haveI : FiniteDimensional K (Ports K) := by unfold Ports; infer_instance
  refine ⟨LinearEquiv.ofFinrankEq E (Ports K) ?_⟩
  apply Nat.pow_right_injective (a := Fintype.card K) (by rw [hk]; nlinarith)
  dsimp only
  rw [← card_eq_pow_finrank,← card_eq_pow_finrank,he]
  simp only [Ports,Fintype.card_fun,Fintype.card_bool,hk,← pow_mul]

def cost (n m : ℕ) := 8*((n+1)*(m+1))+8

theorem bounds (h : cost n m < p) :
    3 < p ∧ 4*n+6 < p ∧ 4*m+6 < p ∧ 2*((n+1)*(m+1)) ≤ p := by
  unfold cost at h
  have ha : n+1 ≤ (n+1)*(m+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hb : m+1 ≤ (n+1)*(m+1) := Nat.le_mul_of_pos_left _ (by omega)
  omega

def layout {K : Type} [Field K] [CharP K p] (F : Plane K p) (h : cost n m < p) :
    Board K p n m F.σ where
  atCell := F.grid
  row := F.rows (bounds h).2.1
  col := F.cols (bounds h).2.2.1
  size := (bounds h).2.2.2

end Andreev
