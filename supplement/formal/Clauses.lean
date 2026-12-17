import Grid

open Finset
noncomputable section
open scoped Classical
namespace Andreev

/-- The parameters n and m are the largest indices, so unused variables are retained. -/
abbrev Formula (n m : ℕ) := Idx m → Fin 3 → Idx n × Bool
abbrev Input (n : ℕ) := Idx n → Bool
variable {n m : ℕ} (F : Formula n m)

def trueAt (x : Input n) (j : Idx m) (a : Fin 3) :=
  x (F j a).1 = (F j a).2

def sat (x : Input n) := ∀ j, ∃ a, trueAt F x j a

def first (x : Input n) (j : Idx m) (a : Fin 3) :=
  trueAt F x j a ∧ ∀ b, b < a → ¬trueAt F x j b

def localTest (i : Idx n) (j : Idx m) (x : Bool) (a : Fin 3) :=
  ((F j a).1 = i → x = (F j a).2) ∧
  ∀ b, b < a → (F j b).1 = i → x ≠ (F j b).2

theorem test_iff (x : Input n) (j : Idx m) (a : Fin 3) :
    (∀ i, localTest F i j (x i) a) ↔ first F x j a := by
  constructor
  · exact fun h => ⟨(h _).1 rfl,fun b hb => (h _).2 b hb rfl⟩
  rintro ⟨ha,hb⟩ i
  constructor
  · rintro rfl
    exact ha
  intro b lt e
  subst i
  exact hb b lt

theorem choose_first {x} (h : sat F x) (j : Idx m) : ∃! a, first F x j a := by
  let S := univ.filter (trueAt F x j)
  obtain ⟨b,hb⟩ := h j
  have hs : S.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  have hh : trueAt F x j (S.min' hs) := (mem_filter.mp (min'_mem S hs)).2
  have le : ∀ a, trueAt F x j a → S.min' hs ≤ a :=
    fun a ha => min'_le _ _ (mem_filter.mpr ⟨mem_univ _,ha⟩)
  exact ⟨_,⟨hh,fun a ha h' => not_lt_of_ge (le a h') ha⟩,fun a ha =>
    le_antisymm (le_of_not_gt fun lt => ha.2 _ lt hh) (le _ ha.1)⟩

abbrev Models := {x : Input n // sat F x}
def pick (x : Models F) (j : Idx m) := (choose_first F x.property j).choose

variable {K : Type} [Field K]
def bit (K : Type) [Field K] (b : Bool) : K := if b then 2 else 1
def slot (K : Type) [Field K] (a : Fin 3) : K := ↑(a.val + 1 : ℕ)

def cells (K : Type) [Field K] : Relation K n m := fun i j u v =>
  ∃ b a, u = bit K b ∧ v = slot K a ∧ localTest F i j b a

theorem bit_inj (K : Type) [Field K] : Function.Injective (bit K) := by
  have t : (2 : K) ≠ 1 := by
    rw [one_add_one_eq_two.symm]
    exact fun h => one_ne_zero (add_left_cancel (h.trans (add_zero _).symm))
  intro a b h
  cases a <;> cases b <;> simp_all [bit,Ne.symm t]

variable {p : ℕ} [CharP K p]
theorem slot_inj (K : Type) [Field K] [CharP K p] (hp : 3 < p) :
    Function.Injective (slot K) := by
  intro i j h
  have := cast_small (p := p) (a := i.val+1) (b := j.val+1) (K := K)
    (by omega) (by omega) h
  exact Fin.ext (by omega)

theorem cells_nonzero (hp : 3 < p) {i j} {u v : K} (h : cells F K i j u v) :
    u ≠ 0 ∧ v ≠ 0 := by
  obtain ⟨b,a,rfl,rfl,_⟩ := h
  have nz : ∀ k : ℕ, k < p → 0 < k → (k : K) ≠ 0 := by
    intro k hk hpos e
    have := cast_small hk (b := 0) (by omega) (e.trans (Nat.cast_zero.symm))
    omega
  exact ⟨by cases b <;> simp only [bit, Bool.false_eq_true,if_false,if_true]
            · exact one_ne_zero
            simpa using nz 2 (by omega) (by omega),
    nz _ (by omega) (by omega)⟩

variable (σ : K →+* K)
def record (x : Models F) : Pair K n m :=
  (fun i => bit K (x.val i),fun j => slot K (pick F x j))

theorem record_ok (x : Models F) : Solution σ (cells F K) (record F x) := by
  refine ⟨?_,?_,fun i j => ⟨x.val i, pick F x j, rfl,rfl,?_⟩⟩
  · intro i
    change σ (bit K (x.val i)) = bit K (x.val i)
    cases x.val i <;> simp [bit,map_ofNat]
  · exact fun _ => map_natCast σ _
  exact (test_iff F x.val j _).mpr (choose_first F x.property j).choose_spec.1 i

def assignments (hp : 3 < p) :
    Models F ≃ {w // Solution σ (cells F K) w} := by
  apply Equiv.ofBijective (fun x => ⟨record F x,record_ok F σ x⟩)
  constructor
  · intro x y e
    exact Subtype.ext (funext fun i => bit_inj K (congrArg (fun z => z.val.1 i) e))
  rintro ⟨⟨r,c⟩,h⟩
  have loc : ∀ i j, ∃ b a, r i = bit K b ∧ c j = slot K a ∧ localTest F i j b a := h.2.2
  choose x y e using loc
  let b := fun i => x i 0
  let a := fun j => y 0 j
  have hh : ∀ j, first F b j (a j) := by
    intro j
    apply (test_iff F b j _).mp
    intro i
    have e1 : b i = x i j := bit_inj K ((e i 0).1.symm.trans (e i j).1)
    have e2 : a j = y i j := slot_inj K hp ((e 0 j).2.1.symm.trans (e i j).2.1)
    rw [e1,e2]
    exact (e i j).2.2
  let v : Models F := ⟨b,fun j => ⟨a j,(hh j).1⟩⟩
  refine ⟨v,Subtype.ext (Prod.ext (funext fun i => (e i 0).1.symm) (funext ?_))⟩
  intro j
  have ea : a j = pick F v j := (choose_first F v.property j).choose_spec.2 _ (hh j)
  change slot K (pick F v j) = c j
  rw [← ea]
  exact (e 0 j).2.1.symm
end Andreev
