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

end LeanVerifiedCrypto
