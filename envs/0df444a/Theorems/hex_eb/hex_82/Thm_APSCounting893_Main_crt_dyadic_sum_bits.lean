-- Prove2me | Theorems.hex_eb.hex_82.Thm_APSCounting893_Main_crt_dyadic_sum_bits
-- name    : APSCounting893.Main.crt_dyadic_sum_bits
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:26.984726+00:00
-- url     : https://prove2.me/theorems/eb82ad80-cb49-5e2c-80a6-f244d2c61e7a
-- title:
--   Uniform bit access to actual dyadic CRT sums
-- statement:
--   Let $K$ be a total integer family whose graph lies in $C_jP$, with a fixed polynomial bound on its output bit length. Decode its three packed fields with a fixed polynomial width $W$. At a computation index $p$, write $a_p,h_p$ for the first and last fields. Assume that every nonzero computation value has an odd index $p$. The actual dyadic sum
--   $$
--   A=\sum_{p<2^{a(|z|+1)^b}}\left\lfloor\frac{a_p h_p\,2^H}{p}\right\rfloor
--   $$
--   has a bit language in $C_{j+25}P$. A zero packed value contributes zero. Here $z$ encodes the computation context, including $H$ in binary, and $a,b$ are arbitrary fixed summation-clock constants. The same family retains all preceding values through a separate carry context, whose sum is exactly $K(x)$.
--
--   This gives uniform bit access to the integer truncations used in CRT comparison, including the high bits. It does not expand either the sum or $2^H$ as explicit input. The odd-index condition follows from basis membership for the CRT inverse-coordinate family.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, proof of Lemma 4.3, p. 10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Dyadic truncations of the displayed rational sum x_i h_i/m_i and iterated addition. Uniform implicit implementation for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_10.hex_21.Def_APSCounting893_Main_CRTDyadicTerms
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.crt_dyadic_sum_bits (K : Word → ℕ) (j e f u v a b : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage K))
    (hK : ∀ x,(K x).bits.length ≤ polyBound e f x.length)
    (hodd : ∀ z,(crtDyadicContext z).headD false=false →
      K (crtDyadicSource z)≠0 → Odd (crtDyadicIndex z)) :
    AtCHLevel (j+25) (NaturalBitLanguage (indexedNaturalSum (crtDyadicTerm K u v) a b)) ∧
      (∀ q,indexedNaturalSum (crtDyadicTerm K u v) a b (true::q)=K q) := by sorry
