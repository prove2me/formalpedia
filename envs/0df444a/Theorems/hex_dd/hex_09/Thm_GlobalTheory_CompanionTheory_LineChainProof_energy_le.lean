-- Prove2me | Theorems.hex_dd.hex_09.Thm_GlobalTheory_CompanionTheory_LineChainProof_energy_le
-- name    : GlobalTheory.CompanionTheory.LineChainProof.energy_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:59:32.050175+00:00
-- url     : https://prove2.me/theorems/dd095976-cd21-5f26-8530-f28a5f3b130e
-- title:
--   Line Chain Proof: energy le
-- statement:
--   The Line Chain Proof construction uses the energy le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L83-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L83-L105

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_dc.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IntegrableOfLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LineChainProof
variable {u g : ℝ → ℂ} {z : ℂ} {R a : ℝ}

theorem GlobalTheory.CompanionTheory.LineChainProof.energy_le (hae : z.re + R = a) (hu : Continuous u) (hg : Continuous g)
    (hd : ∀ t, 0 ≤ t → HasDerivAt u (z * u t + g t) t) {T : ℝ} (hT : 0 ≤ T) {c : ℝ} (hc : 0 < c) :
    wt R u T - wt R u 0 ≤
      (2 * a + c) * (∫ t in (0 : ℝ)..T, wt R u t) + (∫ t in (0 : ℝ)..T, wt R g t) / c := by sorry
