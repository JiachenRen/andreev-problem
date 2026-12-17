import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open Polynomial Finset
open scoped Finset
noncomputable section
namespace Andreev

/-- Coefficients in increasing order, including leading zeroes. -/
abbrev Word (K : Type) (p : ℕ) := Fin p → K
variable {K : Type} [Field K] {p : ℕ}

def ev (c : Word K p) (x : K) := ∑ j : Fin p, c j * x ^ j.val

@[simp] theorem ev_zero (x : K) : ev (0 : Word K p) x = 0 := by simp [ev]

def poly (c : Word K p) := (degreeLTEquiv K p).symm c

theorem ev_poly (c : Word K p) (x : K) : (poly c).val.eval x = ev c x := by
  rw [eval_eq_sum_degreeLTEquiv (poly c).property]
  simp [poly, ev]

theorem interpolate_inj {f : Fin p → K} (hf : Function.Injective f)
    {u v : Word K p} (h : ∀ j, ev u (f j) = ev v (f j)) : u = v := by
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hf
  intro j
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
  exact sub_eq_zero.mpr (h j)

theorem determine (S : Finset K) (hp : S.card = p) {u v : Word K p}
    (h : ∀ x ∈ S, ev u x = ev v x) : u = v := by
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hp)).symm
  exact interpolate_inj (Subtype.val_injective.comp e.injective)
    fun j => h (e j) (e j).property

theorem interpolate [Fintype K] (S : Finset K) (hp : S.card = p) (v : K → K) :
    ∃ u : Word K p, ∀ x ∈ S, ev u x = v x := by
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hp)).symm
  let g : Word K p → Word K p := fun u j => ev u (e j)
  have hg : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun _ _ h => interpolate_inj (Subtype.val_injective.comp e.injective) (congrFun h), rfl⟩
  obtain ⟨u, hu⟩ := hg.2 (fun j => v (e j))
  refine ⟨u, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := e.surjective ⟨x,hx⟩
  change ev u ((⟨x,hx⟩ : S).val) = v ((⟨x,hx⟩ : S).val)
  rw [← hj]
  exact congrFun hu j

theorem poly_ext (S : Finset K) (hp : S.card = p) {u v : K[X]}
    (hu : u.degree < p) (hv : v.degree < p) (h : ∀ x ∈ S, u.eval x = v.eval x) :
    u = v := by
  let a : degreeLT K p := ⟨u, mem_degreeLT.mpr hu⟩
  let b : degreeLT K p := ⟨v, mem_degreeLT.mpr hv⟩
  suffices a = b from congrArg Subtype.val this
  apply (degreeLTEquiv K p).injective
  apply determine S hp
  intro x hx
  rw [← ev_poly, ← ev_poly]
  simpa [poly,a,b] using h x hx

/-- One scalar channel. Axis points are distinct fixed points of the reflection. -/
structure Mirror (K : Type) [Field K] (p : ℕ) (σ : K →+* K) where
  pos : 0 < p
  r : K → K
  inv : Function.Involutive r
  affine : ∃ a b : K, ∀ x, r x = a * σ x + b
  axis : Finset K
  size : axis.card = p
  fixed : ∀ x ∈ axis, r x = x

namespace Mirror
variable {σ : K →+* K} (M : Mirror K p σ)

theorem reflect (u : Word K p) (S : Finset K) (hS : S.card = p)
    (h : ∀ z ∈ S, ev u (M.r z) = σ (ev u z)) :
    ∀ z, ev u (M.r z) = σ (ev u z) := by
  classical
  obtain ⟨a,b,hr⟩ := M.affine
  let f := (poly u).val
  have hd : f.degree < p := mem_degreeLT.mp (poly u).property
  let g : K[X] := C a * X + C b
  have hg : g.natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hf : f.natDegree < p := by
    by_cases e : f = 0
    · simpa [e] using M.pos
    exact (natDegree_lt_iff_degree_lt e).mpr hd
  have hd' : (f.comp g).degree < p := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [natDegree_comp]
    have hn := Nat.mul_le_mul_left f.natDegree hg
    rw [mul_one] at hn
    exact_mod_cast lt_of_le_of_lt hn hf
  have eq : f.comp g = f.map σ := by
    apply poly_ext (S.image σ) ((card_image_of_injective _ σ.injective).trans hS)
      hd' (lt_of_le_of_lt (degree_map_le _ _) hd)
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    simpa only [g,f,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_map,
      eval₂_at_apply,ev_poly,← hr] using h z hz
  intro z
  have hh := congrArg (fun t : K[X] => t.eval (σ z)) eq
  simpa only [g,f,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_map,
      eval₂_at_apply,ev_poly,← hr] using hh

open scoped Classical in
def orbit (s : Finset K) := s ∪ s.image M.r

/-- Padding is selected without using the labels. -/
structure Pad (s : Finset K) where
  nodes : Finset K
  size : nodes.card = p
  incl : M.orbit s ⊆ nodes
  extra : ∀ z ∈ nodes, z ∉ M.orbit s → z ∈ M.axis

theorem pad_exists (s : Finset K) (small : 2 * s.card ≤ p) : Nonempty (M.Pad s) := by
  classical
  have h : (M.orbit s).card ≤ p := by
    unfold orbit
    have := card_union_le s (s.image M.r)
    have h' := card_image_le (s := s) (f := M.r)
    omega
  obtain ⟨t,ht,hu,hc⟩ := exists_subsuperset_card_eq
    (subset_union_left (s₁ := M.orbit s) (s₂ := M.axis)) h
    (M.size.symm.le.trans (card_le_card (subset_union_right (s₁ := M.orbit s) (s₂ := M.axis))) :
      p ≤ (M.orbit s ∪ M.axis).card)
  exact ⟨⟨t, hc, ht, fun _ hz hno => (mem_union.mp (hu hz)).resolve_left hno⟩⟩

namespace Pad
variable {M} {s : Finset K} (D : M.Pad s)

def Legal (u : Word K p) : Prop :=
  (∀ x ∈ M.axis, σ (ev u x) = ev u x) ∧
  ∀ x ∈ D.nodes, x ∉ M.orbit s → ev u x = 0

theorem prop {u : Word K p} (h : D.Legal u) :
    ∀ z, ev u (M.r z) = σ (ev u z) :=
  M.reflect u M.axis M.size fun x hx => by rw [M.fixed x hx, h.1 x hx]

theorem unique {u v : Word K p} (hu : D.Legal u) (hv : D.Legal v)
    (e : ∀ z ∈ s, ev u z = ev v z) : u = v := by
  classical
  apply determine D.nodes D.size
  intro z hz
  by_cases ho : z ∈ M.orbit s
  · rcases mem_union.mp ho with hs | hs
    · exact e _ hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    rw [D.prop hu, D.prop hv, e x hx]
  rw [hu.2 z hz ho,hv.2 z hz ho]

theorem zero : D.Legal 0 := by simp [Legal]

theorem extend [Fintype K] (w : K → K)
    (hw : ∀ z, w (M.r z) = σ (w z)) :
    ∃ u, D.Legal u ∧ ∀ z ∈ s, ev u z = w z := by
  classical
  let v := fun z => if z ∈ M.orbit s then w z else 0
  obtain ⟨u,hu⟩ := interpolate D.nodes D.size v
  have keep : ∀ z ∈ M.orbit s, ev u z = w z :=
    fun z hz => (hu _ (D.incl hz)).trans (if_pos hz)
  have hz : ∀ z ∈ D.nodes, z ∉ M.orbit s → ev u z = 0 :=
    fun z h hn => (hu _ h).trans (if_neg hn)
  have hs := M.reflect u D.nodes D.size (by
    intro x hx
    by_cases ho : x ∈ M.orbit s
    · have hor : M.r x ∈ M.orbit s := by
        rcases mem_union.mp ho with h|h
        · exact mem_union_right _ (mem_image_of_mem _ h)
        obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        rw [M.inv a]
        exact mem_union_left _ ha
      rw [keep _ ho, keep _ hor, hw]
    rw [M.fixed _ (D.extra _ hx ho),hz _ hx ho,map_zero])
  exact ⟨u,⟨fun x hx => by rw [← hs, M.fixed _ hx],hz⟩,
    fun z h => keep _ (mem_union_left _ h)⟩

end Pad
end Mirror
end Andreev
