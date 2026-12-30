# Euclidean algorithm

`gcdEuclid` computes the GCD using repeated remainder operations.

`extendedGcd` also returns integers x and y satisfying

$$ax+by=\gcd(a,b).$$

For example, `extendedGcd 252 105` returns `(21, -2, 5)`.

## Correctness

- `gcdEuclid_correct`: correctness of the GCD computation.
- `extendedGcd_gcd`: correctness of the first returned value.
- `extendedGcd_bezout`: correctness of the Bézout coefficients.

The proofs use strong induction on the second argument.

The extended algorithm will be used to compute modular inverses.
