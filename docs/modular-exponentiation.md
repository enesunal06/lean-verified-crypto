# Modular exponentiation

Computing the full value of a^n before taking the modulus
is impractical for large exponents. Instead, the implementation
reduces intermediate products modulo m.

There are two implementations in `ModularExponentiation.lean`:

- `modPowLinear` uses repeated multiplication.
- `modPowBinary` uses exponentiation by squaring.

## Correctness

The linear version is proved correct by induction on n.
The binary version uses strong induction since each recursive
call reduces the exponent to n / 2.

Both satisfy the specification

$$f(a,n,m)=a^n \bmod m.$$

The proofs rely on the modular reduction lemmas in
`ModularArithmetic.lean`.

## Complexity

The linear version requires n multiplications.
The binary version requires O(log n) multiplications.

The verification covers functional correctness and termination,
not execution time or side-channel resistance.

## Reference

Victor Shoup, A Computational Introduction to Number Theory
and Algebra, Section 3.4.
