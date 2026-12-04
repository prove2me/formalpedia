-- Prove2me | Theorems.hex_f2.hex_89.Thm_GlobalTheory_PMon_Gauss_gC_zero_of_lt_one
-- name    : GlobalTheory.PMon.Gauss.gC_zero_of_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:49:43.132642+00:00
-- url     : https://prove2.me/theorems/f28957bc-e205-58bd-b898-d034d6f2aaf4
-- title:
--   Gauss: g C zero of lt one
-- statement:
--   The Gauss construction uses the g C zero of lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousOnGaussNormAcrisRadiusIco.lean#L13-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousOnGaussNormAcrisRadiusIco.lean#L13-L30

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_45.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisLocallyMonomialStatement
import Definitions.hex_eb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisGaussNormEventuallyMonomial
import Definitions.hex_92.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOnGaussNormAcrisRadiusIco
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Gauss

theorem GlobalTheory.PMon.Gauss.gC_zero_of_lt_one (l : ℕ) [Fact l.Prime] {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    gC l ρ (0 : Formalism.Per.Acris l) = 0 := by sorry
