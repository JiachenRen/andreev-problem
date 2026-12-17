import Pack
open Polynomial Finset
noncomputable section
open scoped Classical
namespace Andreev
variable {E : Type} [Field E] {p : ℕ}

/-- Spend one previously unrestricted row to raise the degree ceiling by one. -/
def raiseAt (a : E) (T : Table E) : Table E := fun x y =>
  if x = a then y = 0 else T x (y / (x-a))

theorem degree_step (a : E) (f : E[X]) :
    (X - C a) * f ∈ degreeLT E (p+1) ↔ f ∈ degreeLT E p := by
  rw [mem_degreeLT,mem_degreeLT,degree_mul,degree_X_sub_C, Nat.cast_add,Nat.cast_one]
  by_cases h : f = 0
  · simp only [h,degree_zero,WithBot.add_bot]
    rw [← Nat.cast_one (R := WithBot ℕ), ← Nat.cast_add]
    exact iff_of_true (WithBot.bot_lt_coe _) (WithBot.bot_lt_coe _)
  rw [degree_eq_natDegree h,add_comm (1 : WithBot ℕ)]
  norm_cast
  omega

def raiseWord (a : E) (u : Word E p) : Word E (p+1) :=
  degreeLTEquiv E _ ⟨(X - C a) * (poly u).val,(degree_step a _).mpr (poly u).property⟩

theorem poly_raise (a : E) (u : Word E p) :
    (poly (raiseWord a u)).val = (X-C a)*(poly u).val := by simp [poly,raiseWord]

theorem raise_eval (a x : E) (u : Word E p) :
    ev (raiseWord a u) x = (x-a)*ev u x := by
  rw [← ev_poly,poly_raise,eval_mul,eval_sub,eval_X,eval_C,ev_poly]

theorem raise_inj (a : E) : Function.Injective (@raiseWord E _ p a) := by
  intro u v h
  have hx := congrArg (fun w : Word E (p+1) => (poly w).val) h
  simp only [poly_raise] at hx
  exact (degreeLTEquiv E _).symm.injective (Subtype.ext
    (mul_left_cancel₀ (X_sub_C_ne_zero a) hx))

theorem raise_zero (a : E) : raiseWord a (0 : Word E p) = 0 := by
  apply (degreeLTEquiv E (p+1)).symm.injective
  rw [map_zero]
  apply Subtype.ext
  change (poly (raiseWord a (0 : Word E p))).val = 0
  simp [poly_raise,show (poly (0 : Word E p)).val = 0 by simp [poly]]

theorem factor (a : E) (v : Word E (p+1)) (h : ev v a = 0) :
    ∃ u : Word E p, raiseWord a u = v := by
  have hd : X-C a ∣ (poly v).val := dvd_iff_isRoot.mpr ((ev_poly v a).trans h)
  obtain ⟨f,hf⟩ := hd
  have hu := (degree_step (p := p) a f).mp (by rw [← hf]; exact (poly v).property)
  let u := degreeLTEquiv E p ⟨f,hu⟩
  refine ⟨u,(degreeLTEquiv E _).symm.injective (Subtype.ext ?_)⟩
  change (poly (raiseWord a u)).val = (poly v).val
  rw [poly_raise,hf]
  simp [poly,u]

theorem raise_iff (a : E) (T : Table E) (free : ∀ y, T a y) (u : Word E p) :
    fits (raiseAt a T) (raiseWord a u) ↔ fits T u := by
  constructor
  · intro h x
    by_cases e : x = a
    · subst x; exact free _
    simpa only [raiseAt,if_neg e,raise_eval,mul_div_cancel_left₀ _ (sub_ne_zero.mpr e)]
      using h x
  intro h x
  by_cases e : x = a
  · subst x; simp [raiseAt,raise_eval]
  simpa only [raiseAt,if_neg e,raise_eval,mul_div_cancel_left₀ _ (sub_ne_zero.mpr e)]
    using h x

def raiseIso (a : E) (T : Table E) (free : ∀ y, T a y) :
    Answers p T ≃ Answers (p+1) (raiseAt a T) := by
  apply Equiv.ofBijective (fun u => ⟨_,(raise_iff a T free u.val).mpr u.property⟩)
  constructor
  · intro u v h
    exact Subtype.ext (raise_inj a (congrArg Subtype.val h))
  rintro ⟨v,hv⟩
  obtain ⟨u,rfl⟩ := factor a v (by simpa [raiseAt] using hv a)
  exact ⟨⟨_,(raise_iff a T free u).mp hv⟩,rfl⟩

theorem commute_drop {a x : E} (ne : x ≠ a) (T : Table E) :
    dropPoint (raiseAt a T) x = raiseAt a (dropPoint T x) := by
  funext z y
  by_cases h : z = a
  · subst z; simp [dropPoint,raiseAt,Ne.symm ne]
  simp [dropPoint,raiseAt,h,div_ne_zero_iff,sub_ne_zero.mpr h]

def Isolated (p : ℕ) (T : Table E) (x : E) :=
  (∀ z, T z 0) ∧ (∀ u : Word E p, fits T u → ev u x = 0 → u = 0) ∧
    ∃ y, T x y ∧ y ≠ 0

theorem nonempty_lists {T : Table E} {x : E} (iso : Isolated p T x) :
    ∀ z, ∃ y, dropPoint T x z y := by
  intro z
  by_cases e : z = x
  · subst z
    obtain ⟨y,h,g⟩ := iso.2.2
    exact ⟨y,h,fun _ => g⟩
  exact ⟨0,iso.1 z,fun h => (e h).elim⟩

theorem isolate_raise {T : Table E} {a x : E} (ne : x ≠ a) (free : ∀ y, T a y)
    (iso : Isolated p T x) : Isolated (p+1) (raiseAt a T) x := by
  constructor
  · intro z
    by_cases h : z = a <;> simp [raiseAt,h,iso.1]
  constructor
  · intro v hv he
    obtain ⟨u,rfl⟩ := factor a v (by simpa [raiseAt] using hv a)
    rw [raise_eval] at he
    rw [iso.2.1 u ((raise_iff a T free u).mp hv)
      ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr ne)), raise_zero]
  obtain ⟨y,h,g⟩ := iso.2.2
  exact ⟨y*(x-a),by simpa [raiseAt,ne,sub_ne_zero.mpr ne] using h,
    mul_ne_zero g (sub_ne_zero.mpr ne)⟩

theorem lift_many (k : ℕ) (T : Table E) (x : E) (s : Finset E)
    (iso : Isolated p T x) (free : ∀ z ∈ s, ∀ y, T z y) (away : x ∉ s) (hk : k ≤ s.card) :
    ∃ U : Table E, Isolated (p+k) U x ∧
      Nonempty (Answers p (dropPoint T x) ≃ Answers (p+k) (dropPoint U x)) := by
  induction k generalizing T s p with
  | zero => exact ⟨T,iso,⟨Equiv.refl _⟩⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by omega)
    have hn : x ≠ a := fun e => away (e.symm ▸ ha)
    have ht : ∀ z ∈ s.erase a, ∀ y, raiseAt a T z y := by
      intro z hz y
      obtain ⟨e,hz'⟩ := mem_erase.mp hz
      simpa only [raiseAt, if_neg e] using free z hz' (y / (z-a))
    obtain ⟨U,hu,⟨eq⟩⟩ := ih _ _ (isolate_raise hn (free a ha) iso) ht
      (fun h => away (mem_of_mem_erase h)) (by rw [card_erase_of_mem ha];omega)
    rw [show p+k.succ = p+1+k by omega]
    refine ⟨U,hu,?_⟩
    rw [commute_drop hn] at eq
    have fd : ∀ y, dropPoint T x a y := fun y => ⟨free a ha y,fun e => (hn e.symm).elim⟩
    exact ⟨(raiseIso a _ fd).trans eq⟩
end Andreev
