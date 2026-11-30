-- Prove2me | Theorems.hex_ef.hex_a2.Thm_AMPLowDeg_RankOne_kcum_chan
-- name    : AMPLowDeg.RankOne.kcum_chan
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:03.839129+00:00
-- url     : https://prove2.me/theorems/efa2d3d7-8ce2-5dfd-a6b1-263b42f95a1e
-- title:
--   Conditional cumulants given the auxiliary channel are posterior cumulants
-- statement:
--   For the auxiliary observation $R=\sqrt s\,\theta+Z$ with $s>0$ and $H=\sqrt sR$, the conditional joint cumulant (2.7) satisfies, almost surely,
--
--   $$\mathcal K_\alpha(R)=C_\alpha(H),$$
--
--   where $C_\alpha(h)$ is the cumulant (4.3) of $(\theta_r,x_e(\theta)\ [\alpha_e\text{ copies}])$ under the product posterior $\bigotimes_i\pi_{s,h_i}$.
--
--   **Formalization Note** The root vertex (the paper's vertex $1$) is an arbitrary `r : Fin n`; the auxiliary channel is `R = \sqrt s\,\theta+Z` at an arbitrary strength $s>0$ (the paper takes $s=q_{\mathrm{AMP}}$).
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, Section 4, statement after eq. (4.3), p. 11

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem kcum_chan (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n : ℕ) (s : ℝ) (hs : 0 < s) (r : Fin n) (α : Edge n → ℕ) :
    Kcum (chanLaw π n) Prod.fst (chanObs s) r α =ᵐ[chanLaw π n]
      fun w => Ccum π s r α (Hfield s w) := by sorry

end AMPLowDeg.RankOne
