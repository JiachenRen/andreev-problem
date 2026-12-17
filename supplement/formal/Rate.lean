import Construction

namespace Andreev
variable {p a b n m : ℕ}

theorem rounded (hp : 3 < p) (ha : 0 < a) (hab : a < b) (hb : b ≤ p) :
    p-1 ≤ a * p^8 / b ∧ a * p^8 / b ≤ p^8 - 5*p := by
  have e : p^4 ≤ p^8 := Nat.pow_le_pow_right (by omega) (by decide)
  have g : (5*p)*b ≤ p^8 := calc
    _ ≤ (5*p)*p := Nat.mul_le_mul_left _ hb
    _ ≤ p^4 := by nlinarith [Nat.mul_le_mul_right (p^2) (show 5 ≤ p^2 by nlinarith)]
    _ ≤ _ := e
  have r := Nat.mul_le_mul_right (p^8) (show a+1 ≤ b by omega)
  have l := Nat.mul_le_mul_right (p^8) ha
  constructor
  · apply le_trans (show p-1 ≤ p by omega)
    apply (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr
    have := Nat.mul_le_mul_right b (show p ≤ 5*p by omega)
    omega
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < b)
  apply (Nat.div_mul_le_self _ _).trans
  rw [Nat.sub_mul,mul_comm (p^8) b]
  rw [Nat.add_mul,one_mul] at r
  omega

/-- Numerator and denominator are independent of the instance in the fixed-rate application. -/
theorem fixed_rate (F : Formula n m) (ha : 0 < a) (hab : a < b) :
    ∃ p : ℕ, ∃ hp : Fact p.Prime, cost n m + b < p ∧ p ≤ 2*(cost n m + b) ∧
      Fintype.card (GaloisField p 8 × GaloisField p 8) ≤ (2*(cost n m + b))^16 ∧
      ∃ T : Table (GaloisField p 8), ∃ x, Realizes F (a*p^8/b) T x := by
  obtain ⟨p,hp,h,h'⟩ := Nat.exists_prime_lt_and_le_two_mul (cost n m+b) (by omega)
  letI : Fact p.Prime := ⟨hp⟩
  have c : cost n m < p := by omega
  have r := rounded (bounds c).1 ha hab (by omega)
  refine ⟨p, inferInstance,h,h',?_,prescribed F p c _ r.1 r.2⟩
  rw [Fintype.card_prod,GaloisField.card p 8 (by decide),← pow_add]
  exact Nat.pow_le_pow_left h' 16
end Andreev
