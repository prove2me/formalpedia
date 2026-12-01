-- Prove2me | Theorems.hex_f2.hex_49.Thm_APSCounting893_Main_implicit_finite_field_remainder_coefficient_zero_in_ch
-- name    : APSCounting893.Main.implicit_finite_field_remainder_coefficient_zero_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T21:19:36.984423+00:00
-- url     : https://prove2.me/theorems/f2494a46-c6d9-5789-aa4e-bc0a9fd8cd13
-- title:
--   Uniform CH coefficient-zero testing after finite-field polynomial reduction
-- statement:
--   Suppose $\rho$ supplies rational pairs with positive denominators, uniform CH bit access and exponential coordinate bitlength. Let $N(x)$ and the indexed coefficient address $s(x,k)$ be computed by actual uniform polynomial-time binary machines.
--
--   There is one total language $L$ in the Counting Hierarchy with the following guarantee. Let $p$ be any binary prime, let $f\in\mathbb F_p[Z]$ be monic of positive degree $d$, and let $R\in\mathbb Z[Z]$ satisfy
--   $$
--   \deg R<N(x),\qquad
--   \rho(s(x,k))=\operatorname{coeff}_k(R)\quad(0\le k<N(x)).
--   $$
--   For each $0\le i<d$,
--   $$
--   L(\operatorname{encode}(x,p,f,i))
--   \iff
--   \operatorname{coeff}_i\bigl((R\bmod p)\bmod f\bigr)=0.
--   $$
--   The input encoding consists of the framed word $x$, the binary characteristic, the length-delimited canonical coefficient list of $f$, and the index $i$. The polynomial $R$ is accessed through $\rho$ and is not expanded into the input.
--
--   The count $N(x)$ can be exponentially large. No denominator is required to be coprime to $p$, and no characteristic lower bound or separability assumption is imposed. This is the coefficientwise reduction step needed for implicitly represented polynomials over power-basis finite extensions.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 6.7, printed pp. 48–49 (PDF pp. 50–51), https://arxiv.org/pdf/2602.17904: integer coefficient recovery followed by reduction modulo the characteristic and the defining polynomial of a finite extension. Used by Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The coefficient identity is linearity of monic polynomial remainder in the power basis.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.implicit_finite_field_remainder_coefficient_zero_in_ch
    (rho:Word → RationalPair) (j c d:ℕ)
    (hBits:AtCHLevel j (RationalOutputBitLanguage rho))
    (hHeight:∀x,(rho x).1.natAbs.bits.length≤2^polyBound c d x.length ∧
      (rho x).2.bits.length≤2^polyBound c d x.length)
    (hPositive:∀x,0 < (rho x).2)
    (N:Word → ℕ) (source:Word × ℕ → Word)
    (hN:ComputableTidilyInPolyTime N encBits encNat)
    (hSource:ComputableTidilyInPolyTime source (encPair encBits encNat) encBits) :
    ∃L:Language,InCountingHierarchy L ∧
      ∀(x:Word) (p:ℕ) (hp:p.Prime) (f:Polynomial (ZMod p)) (i:ℕ) (R:Polynomial ℤ),
        f.Monic → 0 < f.natDegree → i < f.natDegree → R.natDegree < N x →
        (∀k:Fin (N x),(rho (source (x,k.val))).value=((R.coeff k.val:ℤ):ℚ)) →
        (L (pairWord x (encodeNat p++encodeList encodeNat
          ((List.range (f.natDegree+1)).map (fun k=>(f.coeff k).val))++encodeNat i)) ↔
            ((R.map (Int.castRingHom (ZMod p)))%ₘ f).coeff i=0) := by sorry
