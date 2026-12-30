import Mathlib

/-! #Ecuclidean Algorithm -/


namespace LeanVerifiedCrypto

def gcdEuclid (a b : Nat) : Nat :=
  if _h : b = 0 then
    a
  else
    gcdEuclid b (a % b)
termination_by b
decreasing_by
  exact Nat.mod_lt a (by omega)

#eval gcdEuclid 252 105

theorem gcdEuclid_correct (a b : Nat) :
    gcdEuclid a b = Nat.gcd a b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst b
      simp [gcdEuclid]
    · rw [gcdEuclid]
      simp only [dite_eq_right hb]
      have hlt : a % b < b := Nat.mod_lt a (by omega)
      rw [ih (a % b) hlt b]
      rw [Nat.gcd_comm b (a % b), ← Nat.gcd_rec b a, Nat.gcd_comm b a]

def extendedGcd (a b : Nat) : Nat × Int × Int :=
  if _h : b = 0 then
    (a, 1, 0)
  else
    let (g, x, y) := extendedGcd b (a % b)
    (g, y, x - Int.ofNat (a / b) * y)
termination_by b
decreasing_by
  exact Nat.mod_lt a (by omega)

#eval extendedGcd 252 105


theorem extendedGcd_gcd (a b : Nat) :
    (extendedGcd a b).1 = gcdEuclid a b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst b
      simp [extendedGcd, gcdEuclid]
    · have hlt : a % b < b := Nat.mod_lt a (by omega)
      have hrec := ih (a % b) hlt b
      rw [extendedGcd, gcdEuclid]
      simp only [dite_eq_right hb]
      generalize extendedGcd b (a % b) = r at hrec ⊢
      rcases r with ⟨g, x, y⟩
      exact hrec

theorem extendedGcd_bezout (a b : Nat) :
    Int.ofNat a * (extendedGcd a b).2.1 +
    Int.ofNat b * (extendedGcd a b).2.2 =
    Int.ofNat (extendedGcd a b).1 := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst b
      simp [extendedGcd]
    · have hlt : a % b < b := Nat.mod_lt a (by omega)
      have hrec := ih (a % b) hlt b
      rw [extendedGcd]
      simp only [dite_eq_right hb]
      generalize extendedGcd b (a % b) = r at hrec ⊢
      rcases r with ⟨g, x, y⟩
      change Int.ofNat b * x + Int.ofNat (a % b) * y =
        Int.ofNat g at hrec
      change Int.ofNat a * y +
        Int.ofNat b * (x - Int.ofNat (a / b) * y) = Int.ofNat g
      have hdiv : Int.ofNat (a % b) +
          Int.ofNat b * Int.ofNat (a / b) = Int.ofNat a := by
        change (↑(a % b) : Int) + (↑b : Int) * (↑(a / b) : Int) =
          (↑a : Int)
        rw [← Int.natCast_mul, ← Int.natCast_add, Nat.mod_add_div]
      rw [← hrec, ← hdiv]
      ring


theorem extendedGcd_correct (a b : Nat) :
    Int.ofNat a * (extendedGcd a b).2.1 +
    Int.ofNat b * (extendedGcd a b).2.2 =
    Int.ofNat (Nat.gcd a b) := by
  rw [← gcdEuclid_correct a b, ← extendedGcd_gcd a b]
  exact extendedGcd_bezout a b

end LeanVerifiedCrypto
