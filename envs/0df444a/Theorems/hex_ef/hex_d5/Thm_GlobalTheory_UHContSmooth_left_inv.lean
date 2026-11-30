-- Prove2me | Theorems.hex_ef.hex_d5.Thm_GlobalTheory_UHContSmooth_left_inv
-- name    : GlobalTheory.UHContSmooth.left_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:01:06.086178+00:00
-- url     : https://prove2.me/theorems/efd553fd-7017-5cbc-be6b-ca14e0ac16d3
-- title:
--   UHCont Smooth: left inv
-- statement:
--   The UHCont Smooth construction uses the left inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ContinuousRepSmoothOnUH.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ContinuousRepSmoothOnUH.lean#L52-L56

import Mathlib
import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_e0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContinuousRepSmoothOnUH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.UHContSmooth
variable {n : ℕ}

theorem GlobalTheory.UHContSmooth.left_inv {H : Matrix (Fin n) (Fin n) ℂ} (hH : H * H = 1) {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : g ∈ PI.UpqRep.UH H) : (H * gᴴ * H) * g = 1 := by sorry
