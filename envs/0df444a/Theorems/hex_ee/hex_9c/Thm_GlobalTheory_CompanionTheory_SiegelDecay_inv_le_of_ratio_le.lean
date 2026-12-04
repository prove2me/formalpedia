-- Prove2me | Theorems.hex_ee.hex_9c.Thm_GlobalTheory_CompanionTheory_SiegelDecay_inv_le_of_ratio_le
-- name    : GlobalTheory.CompanionTheory.SiegelDecay.inv_le_of_ratio_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:07:26.193391+00:00
-- url     : https://prove2.me/theorems/ee9cc629-8f29-550c-bbc4-4dd7bcaa2e37
-- title:
--   Siegel Decay: inv le of ratio le
-- statement:
--   The Siegel Decay construction uses the inv le of ratio le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RapidDecayOfOneParabolicBounds.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RapidDecayOfOneParabolicBounds.lean#L67-L75

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_5d.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RapidDecayOfOneParabolicBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelDecay

theorem GlobalTheory.CompanionTheory.SiegelDecay.inv_le_of_ratio_le {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) (hprod : ∏ i, ρ i = 1)
    {R : ℝ} (hR : 1 ≤ R) (h : ∀ i j, ρ i / ρ j ≤ R) (i : Fin n) : R⁻¹ ≤ ρ i := by sorry
