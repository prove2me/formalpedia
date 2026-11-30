-- Prove2me | Theorems.hex_e9.hex_2d.Thm_APSCounting893_Main_uniform_prime_ranks
-- name    : APSCounting893.Main.uniform_prime_ranks
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:08:03.002+00:00
-- url     : https://prove2.me/theorems/e92d3bd8-b8bd-5f4d-b730-fb92b88de63f
-- title:
--   Uniform enumeration of odd primes retaining a preceding value oracle
-- statement:
--   Suppose a total natural-number family $C$ has its value graph in $C_jP$, has polynomial output bit length, and satisfies
--   $$
--   C(0B)=\pi_{\mathrm{odd}}(\operatorname{value}(B)).
--   $$
--   There is a total family $E$, with polynomial output bit length and
--   $$
--   \operatorname{Graph}(E)\in C_{j+11}P,
--   $$
--   which retains all preceding values through $E(1x)=C(x)$. It returns zero on the zero-rank input. For every positive rank $k$, the value
--   $$
--   p_k=E(0\operatorname{bits}(k))
--   $$
--   is an odd prime, satisfies $\pi_{\mathrm{odd}}(p_k)=k$, and obeys
--   $$
--   p_k\le4\bigl(8((k+10)^4+1)((k+10)^4+2)+1\bigr).
--   $$
--   Thus the successive odd primes needed for the auxiliary CRT products can be selected uniformly using the same oracle that supplies preceding values.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, Theorem 4.1 proof, p. 11, https://www.cs.rutgers.edu/~allender/papers/division.pdf: selecting successive short primes for disjoint auxiliary CRT products. This uniform bounded-search implementation and carry encoding support Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_36.hex_7c.Def_APSCounting893_Main_OddPrimeCount
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_prime_ranks (C : Word → ℕ) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage C))
    (hC : ∀ x,(C x).bits.length ≤ polyBound c d x.length)
    (hCount : ∀ B : Word,C (false::B)=oddPrimeCount (ofBits B)) :
    ∃ (E : Word → ℕ) (a b : ℕ),
      AtCHLevel (j+11) (NaturalGraphLanguage E) ∧
      (∀ x,(E x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,E (true::x)=C x) ∧
      E (false::(0 : ℕ).bits)=0 ∧
      (∀ k : ℕ,0 < k →
        (E (false::k.bits)).Prime ∧ E (false::k.bits)≠2 ∧
          oddPrimeCount (E (false::k.bits))=k ∧
          E (false::k.bits) ≤ 4*(((k+10)^4+1)*(8*((k+10)^4+2))+1)) := by sorry
