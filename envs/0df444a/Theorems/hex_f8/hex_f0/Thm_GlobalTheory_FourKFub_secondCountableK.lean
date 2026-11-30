-- Prove2me | Theorems.hex_f8.hex_f0.Thm_GlobalTheory_FourKFub_secondCountableK
-- name    : GlobalTheory.FourKFub.secondCountableK
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:51:21.376175+00:00
-- url     : https://prove2.me/theorems/f8f0a683-fdff-4f89-8583-37d0c3ee1aed
-- title:
--   Four KFub: second Countable K
-- statement:
--   The Four KFub construction uses the second Countable K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FourierEtaleKEqIntegralPartialFourier.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FourierEtaleKEqIntegralPartialFourier.lean#L11-L17

import Mathlib
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnifConst
import Definitions.hex_f7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FourierEtaleKEqIntegralPartialFourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.FourKFub
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E]

theorem GlobalTheory.FourKFub.secondCountableK [Unram F E] (A : Et F E) : SecondCountableTopology A.K := by sorry
