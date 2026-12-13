-- Prove2me | Theorems.hex_fd.hex_82.Thm_HlibiciucLeahu2026_eqn_2_3
-- name    : HlibiciucLeahu2026.eqn_2_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:01:52.498125+00:00
-- url     : https://prove2.me/theorems/fd8292c0-8e5f-5362-93b0-a80446109e25
-- title:
--   (2.3): FZ(t) = H(t, t) and FX + FY = FW + FZ
-- statement:
--   The maximum's cdf is the diagonal of H and the latent marginals sum to the observed marginals.
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Eq. (2.3)

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem eqn_2_3 (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (t : ℝ) :
    cdfMax μ t = jointCdf μ t t ∧ cdfX μ t + cdfY μ t = cdfMin μ t + cdfMax μ t := by
  sorry

end HlibiciucLeahu2026
