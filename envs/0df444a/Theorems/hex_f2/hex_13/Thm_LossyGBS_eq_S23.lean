-- Prove2me | Theorems.hex_f2.hex_13.Thm_LossyGBS_eq_S23
-- name    : LossyGBS.eq_S23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:19.260807+00:00
-- url     : https://prove2.me/theorems/f21337ef-7081-56f1-aef6-dde9232843aa
-- title:
--   Eq. (S23) — $0\preceq\Delta\preceq2Y$ implies $\operatorname{Tr}(Y\Delta^2)\le2\operatorname{Tr}(Y^2\Delta)$ and $\operatorname{Tr}\Delta^3\le4\operatorname{Tr}(Y^2\Delta)$
-- statement:
--   Let $Y$ and $\Delta$ be real square matrices of any finite size with $0\preceq\Delta\preceq2Y$ (in the Loewner order, so both are symmetric). Then
--   $$\operatorname{Tr}(Y\Delta^2)\le2\operatorname{Tr}(Y^2\Delta),\qquad \operatorname{Tr}\Delta^3\le4\operatorname{Tr}(Y^2\Delta).$$
--
--   This trace inequality bounds the quadratic and cubic jump terms of the generator of the potential $\Phi$ in Eq. (S24).
--
--   Differences from the source: none.
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Eq. (S23), SM p. 4 (PDF 10)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
import Definitions.hex_28.hex_9d.Def_LossyGBS_Pair
open scoped ENNReal Matrix
open MeasureTheory Filter Topology Asymptotics
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace LossyGBS

/-- **Eq. (S23)** (arXiv:2610.06526v1, SM p. 4, PDF 10).  For real symmetric matrices with
`0 ⪯ ∆ ⪯ 2Y`: `Tr(Y∆²) ≤ 2 Tr(Y²∆)` and `Tr ∆³ ≤ 4 Tr(Y²∆)`. -/
theorem eq_S23 {ι : Type*} [Fintype ι] [DecidableEq ι] (Y Δ : Matrix ι ι ℝ)
    (hΔ : Δ.PosSemidef) (hΔY : ((2 : ℝ) • Y - Δ).PosSemidef) :
    (Y * Δ * Δ).trace ≤ 2 * (Y * Y * Δ).trace ∧ (Δ * Δ * Δ).trace ≤ 4 * (Y * Y * Δ).trace := by sorry

end LossyGBS
