-- Prove2me | Theorems.hex_f0.hex_6d.Thm_AnonPricingLarge_triangular_positive_parameters
-- name    : AnonPricingLarge.triangular_positive_parameters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:41:24.078722+00:00
-- url     : https://prove2.me/theorems/f06da27d-cc35-58fc-8690-ad018fd877b3
-- title:
--   Tail and monopoly revenue of a nondegenerate triangular law
-- statement:
--   For $r>0$ and $0<q<1$, the triangular law is a quasi-regular probability distribution on nonnegative values. Set $a=r/(1-q)$ and $v_*=r/q$. For any $p\ge0$ its inclusive acceptance probability is
--   $$\Pr[V\ge p]=\begin{cases}a/(a+p)&p\le v_*,\\0&p>v_*.\end{cases}$$
--   Its monopoly revenue equals $r$. These identities apply to both buyer groups in the large-market lower-bound instance.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Definition 4 and the paragraph following it, p. 8; Appendix A.1, pp. 21–22.

import Definitions.hex_01.hex_75.Def_AnonPricingLarge_triLaw
import Definitions.hex_81.hex_7b.Def_AnonPricingLarge_IsValueLaw
import Definitions.hex_c2.hex_de.Def_QuerySampleRev_Supplement_IsQuasiRegular
open MeasureTheory Set AnonPricingLarge QuerySampleRev

theorem AnonPricingLarge.triangular_positive_parameters (r q : ℝ) (hr : 0 < r) (hq : 0 < q) (hq1 : q < 1) :
    IsProbabilityMeasure (triLaw r q) ∧ IsValueLaw (triLaw r q) ∧
    (∀ p : ℝ, 0 ≤ p → triLaw r q (Ici p) =
      if p ≤ r/q then ENNReal.ofReal ((r/(1-q))/(r/(1-q)+p)) else 0) ∧
    Supplement.IsQuasiRegular (triLaw r q) ∧ rStar (triLaw r q) = ENNReal.ofReal r := by sorry
