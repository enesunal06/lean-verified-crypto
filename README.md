# Lean Verified Crypto

Formal verification of arithmetic algorithms used in
cryptography, written in Lean 4 using Mathlib.

## Implemented

- Modular reduction lemmas
- Linear modular exponentiation
- Binary modular exponentiation
- Correctness and termination proofs

- Euclidean algorithm
- Extended Euclidean algorithm and Bézout coefficients

## Example

```lean
import LeanVerifiedCrypto

#eval LeanVerifiedCrypto.modPowBinary 3 13 17
-- 12
```

## Build

```bash
lake exe cache get
lake build
```

## Documentation

- [Modular exponentiation](docs/modular-exponentiation.md)

- [Euclidean algorithm](docs/euclidean-algorithm.md)

## Planned

- Extended Euclidean algorithm
- Modular inverse
- Finite field arithmetic
