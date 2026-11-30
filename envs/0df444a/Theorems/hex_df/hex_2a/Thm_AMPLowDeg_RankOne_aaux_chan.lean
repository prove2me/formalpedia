-- Prove2me | Theorems.hex_df.hex_2a.Thm_AMPLowDeg_RankOne_aaux_chan
-- name    : AMPLowDeg.RankOne.aaux_chan
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:32.163691+00:00
-- url     : https://prove2.me/theorems/df2a625e-307f-528c-989f-9afb7ebd3f3d
-- title:
--   Averaged conditional cumulants as Gaussian averages
-- statement:
--   For the auxiliary channel at strength $s>0$, the coefficient $A_\alpha(\theta)=\mathbb E[\mathcal K_\alpha(R)\mid\theta]$ of (2.10) satisfies, almost surely,
--
--   $$A_\alpha(\theta)=\mathbb E_{z\sim\mathcal N(0,I_n)}\big[C_\alpha(s\theta+\sqrt s z)\big].$$
--
--   **Formalization Note** The root vertex (the paper's vertex $1$) is an arbitrary `r : Fin n`; the auxiliary channel is `R = \sqrt s\,\theta+Z` at an arbitrary strength $s>0$ (the paper takes $s=q_{\mathrm{AMP}}$).
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, eq. (2.10) and Section 4, p. 11

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem aaux_chan (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n : ℕ) (s : ℝ) (hs : 0 < s) (r : Fin n) (α : Edge n → ℕ) :
    Aaux π s r α =ᵐ[chanLaw π n] fun w => ∫ z, Ccum π s r α
      (fun i => s * w.1 i + Real.sqrt s * z i) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by sorry

end AMPLowDeg.RankOne
