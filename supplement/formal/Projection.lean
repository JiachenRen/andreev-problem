import Clauses
import Pack

open Finset
noncomputable section
open scoped Classical
namespace Andreev

variable {K E : Type} [Field K] [Field E] [Algebra K E]
  {n m p : ℕ} {σ : K →+* K}
  (L : E ≃ₗ[K] Ports K) (B : Board K p n m σ) (F : Formula n m)

def symbol (K : Type) [Field K] (u v : K) : Ports K := fun a _ => if a then v else u

def incident (i : Idx n) (j : Idx m) := algebraMap K E (B.atCell i j)

theorem separate_cells {i i' : Idx n} {j j' : Idx m}
    (e : B.atCell i j = B.atCell i' j') : i = i' ∧ j = j' := by
  have r := congrArg B.row.readRow e
  have c := congrArg B.col.readRow e
  exact ⟨by simpa only [B.row.read_grid] using r, by simpa only [B.col.read_grid] using c⟩

theorem at_site {v : E} {i : Idx n} {j : Idx m}
    (h : table L B (allowZero (cells F K)) (incident (E := E) B i j) v) :
    v = 0 ∨ ∃ b a, L v = symbol K (bit K b) (slot K a) ∧ localTest F i j b a := by
  obtain ⟨hr,hc,hl⟩ := (h _ rfl).2.2 i j rfl
  have hv : L v = symbol K (L v false false) (L v true false) := by
    funext c d
    cases c
    · exact hr.1 d
    · exact hc.1 d
  rcases hl with ⟨e,f⟩ | ⟨b,a,e,f,ht⟩
  · rw [e,f] at hv
    left
    apply L.injective
    rw [hv,map_zero]
    ext
    simp [symbol]
  · exact Or.inr ⟨b,a,by rw [hv,e,f],ht⟩

theorem site_size [Fintype E] (i : Idx n) (j : Idx m) :
    (univ.filter (table L B (allowZero (cells F K)) (incident (E := E) B i j))).card ≤ 7 := by
  let f := fun ba : Bool × Fin 3 => L.symm (symbol K (bit K ba.1) (slot K ba.2))
  have h : (univ.filter (table L B (allowZero (cells F K)) (incident (E := E) B i j))) ⊆
      insert 0 (univ.image f) := by
    intro v hv
    rcases at_site L B F (mem_filter.mp hv).2 with rfl|⟨b,a,h,_⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image.mpr ⟨(b,a),mem_univ _,L.symm_apply_eq.mpr h.symm⟩)
  exact (card_le_card h).trans ((card_insert_le ..).trans
    ((Nat.add_le_add_right card_image_le 1).trans (by simp)))

def mark := L.symm (symbol K (bit K true) (slot K 0))

def masked (x : Input n) : Table E := fun z y =>
  table L B (cells F K) z y ∧
  ∀ i, z = incident (E := E) B i 0 → y = mark L → x i = true

/-- A locally permitted pair is genuinely present, even for an unsatisfiable formula. -/
theorem at_site_intro (i : Idx n) (j : Idx m) (b : Bool) (a : Fin 3)
    (h : localTest F i j b a) :
    table L B (cells F K) (incident (E := E) B i j)
      (L.symm (symbol K (bit K b) (slot K a))) := by
  intro z eq
  have e := (algebraMap K E).injective eq
  subst z
  rw [L.apply_symm_apply]
  have hb : σ (bit K b) = bit K b := by cases b <;> simp [bit,map_ofNat]
  have ha : σ (slot K a) = slot K a := by simp [slot]
  refine ⟨fun c => ⟨fun _ => hb,fun _ he => ?_⟩,
    fun c => ⟨fun _ => ha,fun _ he => ?_⟩,?_⟩
  · exact (he (mem_union_left _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩))).elim
  · exact (he (mem_union_left _ (mem_image.mpr ⟨(j,i),mem_univ _,rfl⟩))).elim
  intro i' j' e'
  obtain ⟨rfl,rfl⟩ := separate_cells B e'
  exact ⟨⟨fun _ => rfl,hb⟩,⟨fun _ => rfl,ha⟩,⟨b,a,rfl,rfl,h⟩⟩

theorem corner_option (i : Idx n) (j : Idx m) :
    ∃ v : E, table L B (allowZero (cells F K)) (incident (E := E) B i j) v ∧ v ≠ 0 := by
  let b := (F j 0).2
  have ht : localTest F i j b 0 := ⟨fun _ => rfl,fun a h => by omega⟩
  refine ⟨L.symm (symbol K (bit K b) (slot K 0)),?_,?_⟩
  · intro z e
    have h := at_site_intro L B F i j b 0 ht z e
    refine ⟨h.1,h.2.1,?_⟩
    intro i' j' e'
    obtain ⟨u,v,r⟩ := h.2.2 i' j' e'
    exact ⟨u,v,Or.inr r⟩
  · intro e
    have g := congrArg L e
    rw [L.apply_symm_apply,map_zero] at g
    have q : slot K 0 = 0 := congrFun (congrFun g true) false
    simp [slot] at q

theorem anchor_entry (i : Idx n) (h : (F 0 0).2 = true) (x : Input n) :
    masked L B F x (incident (E := E) B i 0) (mark L) ↔ x i = true := by
  refine ⟨fun e => e.2 i rfl rfl, fun hi => ⟨?_,?_⟩⟩
  · exact at_site_intro L B F i 0 true 0 ⟨fun _ => h.symm,fun b hb => by omega⟩
  intro k e _
  have g := (separate_cells B ((algebraMap K E).injective e)).1
  exact g ▸ hi

variable [Fintype K] [CharP K p] (big : 3 < p)

theorem get_row (big : 3 < p) (v : Models F) (i : Idx n) (j : Idx m) :
    let u := (gridIso L B (cells F K)).symm ((assignments F σ big) v)
    L (ev u.val (incident (E := E) B i j)) = symbol K (bit K (v.val i)) (slot K (pick F v j)) := by
  intro u
  have h := B.decode _ ((fits_iff L B (cells F K) _).mp u.property)
  have e : B.read (unpack L u.val) = record (K := K) F v :=
    congrArg Subtype.val ((gridIso L B (cells F K)).apply_symm_apply ((assignments F σ big) v))
  rw [e] at h
  rw [incident,packed_eval]
  funext a b
  cases a
  · exact h.1 i j b
  · exact h.2 i j b

include big in
theorem mask_iff (anchor : ∀ v : Models F, trueAt F v.val 0 0) (x : Input n) :
    (∃ u : Word E p, fits (masked L B F x) u) ↔
      ∃ v : Models F, ∀ i, v.val i = true → x i = true := by
  let e := (assignments F σ big).trans (gridIso L B (cells F K)).symm
  have atMark : ∀ (v : Models F) (i : Idx n),
      ev (e v).val (incident (E := E) B i 0) = mark L ↔ v.val i = true := by
    intro v i
    have h : (0 : Fin 3) = pick F v 0 :=
      (choose_first F v.property 0).choose_spec.2 0
        ⟨anchor v, fun b hb => by omega⟩
    have k := get_row L B F big v i 0
    change L (ev (e v).val _) = _ at k
    rw [← h] at k
    rw [← L.injective.eq_iff,k,mark,L.apply_symm_apply]
    exact ⟨fun a => bit_inj K (congrFun (congrFun a false) false),fun a => by rw [a]⟩
  constructor
  · rintro ⟨u,h⟩
    let w : Answers p (table L B (cells F K)) := ⟨u,fun z => (h z).1⟩
    refine ⟨e.symm w,fun i hi => (h _).2 i rfl ?_⟩
    have a := (atMark _ i).mpr hi
    rw [e.apply_symm_apply] at a
    exact a
  · rintro ⟨v,h⟩
    refine ⟨(e v).val,fun z => ⟨(e v).property z,?_⟩⟩
    rintro i rfl he
    exact h i ((atMark _ _).mp he)

end Andreev
