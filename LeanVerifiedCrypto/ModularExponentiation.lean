import LeanVerifiedCrypto.ModularArithmetic
/-! # Modular exponentiation -/
namespace LeanVerifiedCrypto

def modPowLinear (a n m : Nat) : Nat :=
  match n with
  | 0 => 1 % m
  | k + 1 => (a * modPowLinear a k m) % m
#eval modPowLinear 3 13 17

theorem modPowLinear_correct (a n m : Nat) :
    modPowLinear a n m = a ^ n % m := by
  induction n with
  | zero =>
    simp [modPowLinear]
  | succ k ih =>
    rw [modPowLinear]
    rw [ih]
    rw [mul_reduce_right]
    rw [pow_succ']

def modPowBinary (a n m : Nat) : Nat :=
  if h : n = 0 then
    1 % m
  else
    let r := modPowBinary a (n / 2) m
    let s := ( r * r) % m
    if n % 2 = 0 then s
    else (a * s) % m
termination_by n
decreasing_by omega
#eval modPowBinary 3 13 17

theorem modPowBinary_correct (a n m : Nat) :
    modPowBinary a n m = a ^ n % m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp [modPowBinary]
    · have hlt : n / 2 < n := by omega
      have hr := ih (n / 2) hlt
      rw [modPowBinary]
      simp only [dite_eq_right hn, hr]
      by_cases he : n % 2 = 0
      · simp only [ite_eq_left he]
        rw [mul_reduce_both]
        rw [← pow_add]
        have h : n / 2 + n / 2 = n := by omega
        rw [h]
      · simp only [ite_eq_right he]
        rw [mul_reduce_both]
        rw [mul_reduce_right]
        rw [← pow_add a (n / 2) (n / 2)]
        rw [← pow_succ']
        have h : n / 2 + n / 2 + 1 = n := by omega
        rw [h]


theorem modPowBinary_eq_linear (a n m : Nat) :
    modPowBinary a n m = modPowLinear a n m := by
  rw [modPowBinary_correct, modPowLinear_correct]

end LeanVerifiedCrypto
