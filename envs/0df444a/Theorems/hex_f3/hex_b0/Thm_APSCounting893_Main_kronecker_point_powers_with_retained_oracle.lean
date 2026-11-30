-- Prove2me | Theorems.hex_f3.hex_b0.Thm_APSCounting893_Main_kronecker_point_powers_with_retained_oracle
-- name    : APSCounting893.Main.kronecker_point_powers_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T22:22:11.847371+00:00
-- url     : https://prove2.me/theorems/f3b0b85b-61e6-424b-afd4-9bca4ce9e818
-- title:
--   Uniform Kronecker point powers retaining an ambient oracle
-- statement:
--   Let $F$ be a natural-valued oracle with full output bit language in $C_jP$ and a common exponential-polynomial bit-length bound. Let the radix $B(x)$ and nonnegative integer base $a(x)$ be polynomial-time computable from binary input.
--
--   There is one natural-valued dictionary $G$, with full bit language in $C_{j+4445}P$, positive rational-node denominators and a common exponential-polynomial bit-length bound, such that
--   $$G(1111x)=F(x).$$
--   For a framed query $w$ let $x=\operatorname{unframe}(w)$ and $i=\operatorname{ofBits}(\operatorname{dropFrame}(w))$. If $i\le |x|$, its actual rational-node output is
--   $$\operatorname{value}_G(\operatorname{node}(w,\varnothing))=a(x)^{B(x)^i}.$$
--   The formal statement supplies the node encoding explicitly. Zero bases, zero radices and exponent index zero are included.
--
--   Taking $a(x)$ to be a selected grid node provides the Kronecker coordinates used by multivariate interpolation. The preceding oracle data remain available for later polynomial evaluation.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 3.3 and its Kronecker substitution, printed p. 20 (PDF p. 22), and Section 6.1, printed pp. 42–43 (PDF pp. 44–45), https://arxiv.org/pdf/2602.17904. This explicitly implements evaluation at the integer Kronecker points used in that proof. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.kronecker_point_powers_with_retained_oracle (F B a : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat) :
    ∃ (G : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+4445) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C E z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 4 true++x)=F x) ∧
      ∀ w,ofBits (dropFrame w) ≤ (unframe w).length →
        rationalNodeValue G (encPair encBits (encList encNat) (w,[]))=
          (a (unframe w) : ℚ)^(B (unframe w)^ofBits (dropFrame w)) := by sorry
