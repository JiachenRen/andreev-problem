import Grid

open Finset
noncomputable section
open scoped Classical
namespace Andreev

abbrev Table (E : Type) := E → E → Prop
variable {K E : Type} [Field K] [Field E] {p n m : ℕ} {σ : K →+* K}

def fits (T : Table E) (u : Word E p) := ∀ z, T z (ev u z)
abbrev Answers (p : ℕ) (T : Table E) := {u : Word E p // fits T u}

def dropPoint (T : Table E) (x : E) : Table E :=
  fun z y => T z y ∧ (z = x → y ≠ 0)

theorem fits_drop (T : Table E) (x : E) (u : Word E p) :
    fits (dropPoint T x) u ↔ fits T u ∧ ev u x ≠ 0 := by
  exact ⟨fun h => ⟨fun z => (h z).1,(h x).2 rfl⟩,fun h z => ⟨h.1 z,fun e => e.symm ▸ h.2⟩⟩

variable [Algebra K E] (L : E ≃ₗ[K] Ports K)
def unpack (u : Word E p) : Four K p := fun a b j => L (u j) a b
def pack (w : Four K p) : Word E p := fun j => L.symm (fun a b => w a b j)

theorem unpack_pack (w : Four K p) : unpack L (pack L w) = w := by
  funext a b j
  simp [pack,unpack]

theorem pack_unpack (u : Word E p) : pack L (unpack L u) = u := by
  funext j
  simp [pack,unpack]

theorem unpack_zero : unpack L (0 : Word E p) = 0 := by
  funext a b _
  simp [unpack]

/-- Components commute with evaluation precisely at the embedded addresses used here. -/
theorem packed_eval (u : Word E p) (z : K) :
    L (ev u (algebraMap K E z)) = values (unpack L u) z := by
  have he : ev u (algebraMap K E z) = ∑ j, z ^ j.val • u j := by
    unfold ev
    apply sum_congr rfl
    intro j _
    rw [Algebra.smul_def,map_pow,mul_comm]
  rw [he,map_sum]
  funext a b
  simp only [sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    values,Lane.showAt,ev,unpack]
  exact sum_congr rfl fun j _ => mul_comm _ _

variable (B : Board K p n m σ) (C : Relation K n m)

/-- Outside K all values are permitted. At a K address the four coordinates
    are restricted together by the local rule. -/
def table : Table E := fun x v =>
  ∀ z : K, algebraMap K E z = x → B.rule C z (L v)

theorem fits_iff (u : Word E p) :
    fits (table L B C) u ↔ B.Good C (unpack L u) := by
  constructor
  · intro h z
    rw [← packed_eval]
    exact h _ z rfl
  intro h x z eq
  subst x
  rw [packed_eval]
  exact h z

theorem outside (x : E) (h : x ∉ Set.range (algebraMap K E)) (v : E) :
    table L B C x v := fun z hz => (h ⟨z,hz⟩).elim

def gridIso [Fintype K] :
    Answers p (table L B C) ≃ {w // Solution σ C w} := by
  apply Equiv.ofBijective (fun u =>
    ⟨B.read (unpack L u.val),B.sound C ((fits_iff L B C u.val).mp u.property)⟩)
  constructor
  · intro u v eq
    have e := B.inject C ((fits_iff L B C _).mp u.property)
      ((fits_iff L B C _).mp v.property) (congrArg Subtype.val eq)
    exact Subtype.ext (by simpa only [pack_unpack] using congrArg (pack L) e)
  rintro ⟨a,ha⟩
  obtain ⟨u,hu,ea⟩ := B.complete C ha
  have f : fits (table L B C) (pack L u) :=
    (fits_iff L B C _).mpr (by rwa [unpack_pack])
  refine ⟨⟨_,f⟩,Subtype.ext ?_⟩
  change B.read (unpack L (pack L u)) = a
  rwa [unpack_pack]

def allowZero (C : Relation K n m) : Relation K n m :=
  fun i j x y => (x = 0 ∧ y = 0) ∨ C i j x y

theorem zero_good : B.Good (allowZero C) 0 := by
  intro z
  simp [Board.rule,Lane.test,values,Lane.showAt,same,allowZero]

theorem zero_graph (x : E) : table L B (allowZero C) x 0 := by
  have h : fits (table L B (allowZero C)) (0 : Word E p) :=
    (fits_iff _ _ _ _).mpr (by rw [unpack_zero]; exact zero_good B C)
  simpa using h x

def Separate (C : Relation K n m) :=
  ∀ i j u v, C i j u v → u ≠ 0 ∧ v ≠ 0

theorem zero_or {w} (sep : Separate C) (h : Solution σ (allowZero C) w) :
    w = 0 ∨ Solution σ C w := by
  by_cases e : w.1 0 = 0
  · have hc : ∀ j, w.2 j = 0 := by
      intro j
      rcases h.2.2 0 j with a|a
      · exact a.2
      exact ((sep _ _ _ _ a).1 e).elim
    left
    refine Prod.ext (funext ?_) (funext hc)
    intro i
    rcases h.2.2 i 0 with a|a
    · exact a.1
    exact ((sep _ _ _ _ a).2 (hc 0)).elim
  right
  have hc : ∀ j, w.2 j ≠ 0 := by
    intro j
    rcases h.2.2 0 j with a|a
    · exact (e a.1).elim
    exact (sep _ _ _ _ a).2
  exact ⟨h.1,h.2.1, fun i j => (h.2.2 i j).resolve_left fun a => hc j a.2⟩

theorem split (sep : Separate C) (u : Word E p) :
    fits (table L B (allowZero C)) u ↔ u = 0 ∨ fits (table L B C) u := by
  rw [fits_iff, fits_iff]
  constructor
  · intro h
    rcases zero_or C sep (B.sound _ h) with e|e
    · left
      have eq := B.inject _ h (zero_good B C)
        (by rw [e]; simp [Board.read]; rfl)
      have he := congrArg (pack L) eq
      rw [pack_unpack] at he
      rw [he, ← unpack_zero L,pack_unpack]
    right
    intro z
    refine ⟨(h z).1,(h z).2.1,?_⟩
    rintro i j rfl
    have hs := (h _).2.2 i j rfl
    refine ⟨hs.1,hs.2.1,?_⟩
    change C i j (ev (unpack L u false false) _) (ev (unpack L u true false) _)
    rw [(B.decode _ h).1,(B.decode _ h).2]
    exact e.2.2 i j
  rintro (rfl|h)
  · rw [unpack_zero]
    exact zero_good B C
  exact fun z => ⟨(h z).1,(h z).2.1, fun i j e =>
    ⟨((h z).2.2 i j e).1, ((h z).2.2 i j e).2.1, Or.inr ((h z).2.2 i j e).2.2⟩⟩

theorem at_corner (sep : Separate C) (u : Word E p) (h : fits (table L B C) u) :
    ev u (algebraMap K E (B.atCell 0 0)) ≠ 0 := by
  intro e
  have t := (h _ (B.atCell 0 0) rfl).2.2 0 0 rfl
  rw [e,map_zero] at t
  exact (sep _ _ _ _ t.2.2).1 rfl

theorem after_deletion (sep : Separate C) (u : Word E p) :
    fits (dropPoint (table L B (allowZero C)) (algebraMap K E (B.atCell 0 0))) u ↔
    fits (table L B C) u := by
  rw [fits_drop, split L B C sep]
  exact ⟨fun h => h.1.resolve_left (by intro e; apply h.2; rw [e,ev_zero]),
    fun h => ⟨Or.inr h, at_corner L B C sep u h⟩⟩
end Andreev
