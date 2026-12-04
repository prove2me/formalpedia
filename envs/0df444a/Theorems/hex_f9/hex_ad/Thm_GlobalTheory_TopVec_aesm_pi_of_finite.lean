-- Prove2me | Theorems.hex_f9.hex_ad.Thm_GlobalTheory_TopVec_aesm_pi_of_finite
-- name    : GlobalTheory.TopVec.aesm_pi_of_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:03:52.827842+00:00
-- url     : https://prove2.me/theorems/f9ad1631-73da-5ede-a7fa-4b9814007317
-- title:
--   Top Vec: aesm pi of finite
-- statement:
--   The Top Vec construction uses the aesm pi of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/AestronglyMeasurableTopVectorSmoothCoefficient.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/AestronglyMeasurableTopVectorSmoothCoefficient.lean#L12-L20

import Mathlib
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Jets_ImportsAlt
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_eb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BigCellVectorAestronglyMeasurable
import Definitions.hex_80.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LiftedWordContinuousOnGPos
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AestronglyMeasurableTopVectorSmoothCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.TopVec Filter Topology MeasureTheory
open GlobalTheory GlobalTheory.TopVec

theorem GlobalTheory.TopVec.aesm_pi_of_finite {α ι E : Type} [MeasurableSpace α] {μ : Measure α} [Finite ι] [NormedAddCommGroup E]
    (f : α → ι → E) (hf : ∀ i, AEStronglyMeasurable (fun a => f a i) μ) : AEStronglyMeasurable f μ := by sorry
