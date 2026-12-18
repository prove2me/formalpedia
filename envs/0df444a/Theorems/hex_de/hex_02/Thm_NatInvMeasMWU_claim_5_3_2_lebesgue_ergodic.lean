-- Prove2me | Theorems.hex_de.hex_02.Thm_NatInvMeasMWU_claim_5_3_2_lebesgue_ergodic
-- name    : NatInvMeasMWU.claim_5_3_2_lebesgue_ergodic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:28:11.373999+00:00
-- url     : https://prove2.me/theorems/de02ee3a-59a3-52ef-8d87-01d1a06bac10
-- title:
--   Section 5.3.2 — $f_{MW}$ is ergodic with respect to Lebesgue measure
-- statement:
--   Let $(a,b)$ satisfy $27.5\le a\le 40$, $\tfrac14\le b\le\tfrac12$, $F_{a,b}^2(y_r)=y_l$ and $F_{a,b}^3(y_l)=y_f$ (notation as in the Section 5.3.2 claim: $F_{a,b}(y)=y+b-\frac1{e^{-ay}+1}$, $y_l,y_r$ its critical points, $y_f$ its fixed point). Then the MWU map $f_{MW}$ on $[0,1]$ is **ergodic with respect to Lebesgue measure** $\lambda$: for every Borel set $A\subseteq[0,1]$ with $f_{MW}^{-1}(A)=A$,
--
--   $$\lambda(A)=0\qquad\text{or}\qquad\lambda([0,1]\setminus A)=0 .$$
--
--   Lebesgue measure is not invariant here; only the invariant sets are constrained.
--
--   This property gives the rest of the Section 5.3.2 claim. Every acim is then ergodic, so any two acims coincide: their average is an ergodic acim with respect to which both are absolutely continuous. An attracting periodic orbit is also impossible. Its basin would be an invariant set of positive Lebesgue measure, hence of full measure, so an acim would concentrate on the finite orbit. The paper proves uniqueness on p. 12, using the critical relation $F^2(y_r)=y_l$ to rule out two acims with disjoint supports.
--
--   **Formalization Note** Stated with Mathlib's `PreErgodic` (invariant measurable sets are a.e. trivial), which does not require the reference measure to be invariant.
-- source:
--   Bielawski, Chotibut, Falniowski, Misiurewicz, Piliouras, arXiv:2607.21805v1, Section 5.3.2, p. 11 (PDF 12) (uniqueness argument: 'The measure is unique, since otherwise the right critical point would be in the support of one measure and the left one in the support of the other...') and Section 5.3 case 1.b.i (no attracting periodic orbits)

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
import Definitions.hex_b3.hex_9d.Def_NatInvMeasMWU_Interval
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open MeasureTheory

namespace NatInvMeasMWU

theorem claim_5_3_2_lebesgue_ergodic (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40)
    (hb₁ : 1 / 4 ≤ b) (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    PreErgodic (fMWI a b) (volume : Measure unitInterval) := by sorry

end NatInvMeasMWU
