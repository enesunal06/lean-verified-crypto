import LeanVerifiedCrypto.EuclideanAlgorithm

namespace LeanVerifiedCrypto

def modInverse (a m : Nat) : Option Nat :=
  let (g, x, _) := extendedGcd a m
  if 1 < m ∧ g = 1 then
    some ((x % Int.ofNat m).toNat)
  else
    none

#eval modInverse 3 11
#eval modInverse 10 17
#eval modInverse 6 15
#eval modInverse 3 1


theorem modInverse_none_iff (a m : Nat) :
    modInverse a m = none ↔ ¬ (1 < m ∧ Nat.gcd a m = 1) := by
  have hg : (extendedGcd a m).1 = Nat.gcd a m := by
    rw [extendedGcd_gcd, gcdEuclid_correct]
  unfold modInverse
  generalize extendedGcd a m = r at hg ⊢
  rcases r with ⟨g, x, y⟩
  change g = Nat.gcd a m at hg
  rw [← hg]
  by_cases h : 1 < m ∧ g = 1
  · simp [h]
  · simp [h]

end LeanVerifiedCrypto
