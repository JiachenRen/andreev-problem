import Projection
import Fields
import Padding
open Finset
noncomputable section
open scoped Classical
namespace Andreev

variable {K E : Type} [Field K] [Field E] {n m p d : ℕ} {σ : K →+* K}

def Realizes (F : Formula n m) (d : ℕ) (T : Table E) (x : E) :=
  Isolated (d+1) T x ∧ Nonempty (Models F ≃ Answers (d+1) (dropPoint T x))

theorem model_iff {F : Formula n m} {T : Table E} {x} (h : Realizes F d T x) :
    (∃ a, sat F a) ↔ ∃ u : Word E (d+1), fits (dropPoint T x) u := by
  obtain ⟨e⟩ := h.2
  exact ⟨fun ⟨a,ha⟩ => ⟨_,(e ⟨a,ha⟩).property⟩,fun ⟨w,hw⟩ => ⟨_,(e.symm ⟨w,hw⟩).property⟩⟩

def addZero {T : Table E} {x} (h : Isolated p T x) :
    Option (Answers p (dropPoint T x)) ≃ Answers p T := by
  have z : fits T (0 : Word E p) := by intro a; rw [ev_zero]; exact h.1 a
  let ins : Option (Answers p (dropPoint T x)) → Answers p T
    | none => ⟨0,z⟩
    | some u => ⟨u.val, ((fits_drop _ _ _).mp u.property).1⟩
  have nz : ∀ u : Answers p (dropPoint T x), u.val ≠ 0 := by
    intro u e
    exact ((fits_drop _ _ _).mp u.property).2 (by rw [e,ev_zero])
  apply Equiv.ofBijective ins
  constructor
  · intro a b e
    have k := congrArg Subtype.val e
    cases a <;> cases b
    · rfl
    · exact (nz _ k.symm).elim
    · exact (nz _ k).elim
    · exact congrArg some (Subtype.ext k)
  intro u
  by_cases eq : ev u.val x = 0
  · exact ⟨none,Subtype.ext (h.2.1 _ u.property eq).symm⟩
  exact ⟨some ⟨u.val,(fits_drop _ _ _).mpr ⟨u.property,eq⟩⟩,rfl⟩

theorem counts [Fintype E] {F : Formula n m} {T : Table E} {x} (h : Realizes F d T x) :
    Fintype.card (Answers (d+1) (dropPoint T x)) = Fintype.card (Models F) ∧
    Fintype.card (Answers (d+1) T) = Fintype.card (Models F) + 1 := by
  have k := (Fintype.card_congr h.2.some).symm
  refine ⟨k,?_⟩
  rw [← Fintype.card_congr (addZero h.1),Fintype.card_option,k]

section Reserve
variable [Algebra K E] (L : E ≃ₗ[K] Ports K) (B : Board K p n m σ)

def axes {g : Idx n → Idx m → K} (l : Lane K p σ n m g) :=
  (l.mir false).axis ∪ (l.mir true).axis

theorem axes_bound {g : Idx n → Idx m → K} (l : Lane K p σ n m g) :
    (axes l).card ≤ 2*p := by
  apply (card_union_le _ _).trans
  rw [(l.mir false).size,(l.mir true).size,two_mul]

theorem axes_free {g : Idx n → Idx m → K} (l : Lane K p σ n m g)
    (h : 2*((n+1)*(m+1)) ≤ p) {z} (hz : z ∉ axes l) (v : Bool → K) :
    l.test h z v := by
  intro b
  have ha : z ∉ (l.mir b).axis := by
    cases b
    · exact fun h' => hz (mem_union_left _ h')
    · exact fun h' => hz (mem_union_right _ h')
  exact ⟨fun a => (ha a).elim,fun e o => (ha ((l.pad h b).extra _ e o)).elim⟩

def active (E : Type) [Field E] [Algebra K E] (B : Board K p n m σ) :=
  (sites B.atCell ∪ (axes B.row ∪ axes B.col)).image (algebraMap K E)

theorem active_bound : (active E B).card ≤ 5*p := by
  apply card_image_le.trans
  apply (card_union_le _ _).trans
  have hs := sites_small B.atCell
  have ha := (card_union_le _ _).trans (Nat.add_le_add (axes_bound B.row) (axes_bound B.col))
  have := B.size
  omega

theorem untouched (C : Relation K n m) {x : E} (hx : x ∉ active E B) :
    ∀ y, table L B C x y := by
  intro y z e
  have h : z ∉ sites B.atCell ∪ (axes B.row ∪ axes B.col) :=
    fun hz => hx (mem_image.mpr ⟨z,hz,e⟩)
  simp only [mem_union,not_or] at h
  refine ⟨axes_free _ _ h.2.1 _,axes_free _ _ h.2.2 _,?_⟩
  intro i j eq
  exact (h.1 (mem_image.mpr ⟨(i,j),mem_univ _,eq⟩)).elim

variable [Fintype K] [CharP K p] (F : Formula n m)

theorem base (big : 3 < p) :
    let T := table L B (allowZero (cells F K))
    let x := algebraMap K E (B.atCell 0 0)
    Isolated p T x ∧ Nonempty (Models F ≃ Answers p (dropPoint T x)) := by
  have sep : Separate (cells F K) := fun _ _ _ _ => cells_nonzero F big
  refine ⟨⟨zero_graph L B _,?_,corner_option L B F 0 0⟩,?_⟩
  · intro u h e
    exact ((split L B _ sep u).mp h).resolve_right fun a => at_corner L B _ sep u a e
  exact ⟨((assignments F σ big).trans (gridIso L B (cells F K)).symm).trans
    (Equiv.subtypeEquivRight (fun w => (after_deletion L B _ sep w).symm))⟩

include L B in
theorem padded [Fintype E] (big : 3 < p)
    (lower : p ≤ d+1) (upper : d+1-p + 5*p ≤ Fintype.card E) :
    ∃ T : Table E, ∃ x, Realizes F d T x := by
  let C := allowZero (cells F K)
  let x := algebraMap K E (B.atCell 0 0)
  have hh := base L B F big
  have hact : x ∈ active E B := mem_image.mpr ⟨B.atCell 0 0,
    mem_union_left _ (mem_image.mpr ⟨(0,0),mem_univ _,rfl⟩),rfl⟩
  let s := univ \ active E B
  have cs : Fintype.card E ≤ s.card + (active E B).card := by
    dsimp only [s]
    rw [card_sdiff_add_card,← card_univ]
    exact card_le_card (subset_union_left)
  have cap : d+1-p ≤ s.card := by have := active_bound (E := E) B; omega
  obtain ⟨U,hU,⟨e⟩⟩ := lift_many (d+1-p) (table L B C) x s hh.1
    (fun _ h => untouched L B C (mem_sdiff.mp h).2)
    (fun h => (mem_sdiff.mp h).2 hact) cap
  rw [Nat.add_sub_of_le lower] at hU e
  exact ⟨U,x,hU,⟨hh.2.some.trans e⟩⟩
end Reserve

/-- The output field has prescribed size and the only arithmetic restrictions on
    the prime and degree are the displayed bounds. -/
theorem prescribed (F : Formula n m) (p : ℕ) [Fact p.Prime] (h : cost n m < p)
    (d : ℕ) (lo : p-1 ≤ d) (hi : d ≤ p^8 - 5*p) :
    ∃ T : Table (GaloisField p 8), ∃ x, Realizes F d T x := by
  let K := GaloisField p 2
  let E := GaloisField p 8
  letI : Algebra K E := (embed p).toRingHom.toAlgebra
  have hk := GaloisField.card p 2 (by decide)
  have he := GaloisField.card p 8 (by decide)
  have big := (bounds h).1
  obtain ⟨S⟩ := plane_exists K big hk
  obtain ⟨L⟩ := coordinates K E hk he big
  have h8 : 5*p ≤ p^8 := by
    have e : p^3 ≤ p^8 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith [show 5*p ≤ p^3 by nlinarith [Nat.mul_le_mul_right p (show 5 ≤ p^2 by nlinarith)]]
  exact padded L (layout S h) F big (by omega) (by rw [he];omega)

theorem main_reduction (F : Formula n m) :
    ∃ p : ℕ, ∃ hp : Fact p.Prime, cost n m < p ∧ p ≤ 2 * cost n m ∧
      Fintype.card (GaloisField p 8) = p^8 ∧
      ∃ T : Table (GaloisField p 8), ∃ x, Realizes F (p-1) T x := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (cost n m) (by unfold cost; omega)
  letI : Fact p.Prime := ⟨hp⟩
  have big := (bounds hlo).1
  refine ⟨p, inferInstance, hlo, hhi,GaloisField.card p 8 (by decide),
    prescribed F p hlo _ le_rfl ?_⟩
  have e : p^3 ≤ p^8 := Nat.pow_le_pow_right (by omega) (by decide)
  have a : 6*p ≤ p^3 := by nlinarith [Nat.mul_le_mul_right p (show 6 ≤ p^2 by nlinarith)]
  omega
end Andreev
