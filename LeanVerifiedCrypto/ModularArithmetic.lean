import Mathlib
/-!
# Modular arithmetic
Lemmas for modular reduction and exponentiation.
-/
namespace LeanVerifiedCrypto


theorem mul_reduce_left (a b m : Nat) :
    ((a % m) * b) % m = (a * b) % m := by
  rw [Nat.mul_mod ( a % m) b m]
  rw [Nat.mod_mod]
  rw [← Nat.mul_mod a b m]

theorem mul_reduce_right (a b m : Nat) :
    (a * (b % m)) % m = (a * b) % m := by
  rw [Nat.mul_comm a (b % m)]
  rw [mul_reduce_left b a m]
  rw [Nat.mul_comm b a]

theorem mul_reduce_both (a b m : Nat) :
    ((a % m) * (b % m)) % m = ( a * b) % m := by
  rw [mul_reduce_left a (b % m) m]
  rw [mul_reduce_right a b m]


end LeanVerifiedCrypto
