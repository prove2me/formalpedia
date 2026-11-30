-- Prove2me | Theorems.hex_ff.hex_13.Thm_GlobalTheory_JR_Step_embHom_last_last
-- name    : GlobalTheory.JR.Step.embHom_last_last
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T17:36:05.076692+00:00
-- url     : https://prove2.me/theorems/ff13e75c-6aa4-4843-85e2-c80c73b4b26f
-- title:
--   Step: emb Hom last last
-- statement:
--   The Step construction uses the emb Hom last last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryActLiftHermitianBlockMemIntegralUnitaryMu.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryActLiftHermitianBlockMemIntegralUnitaryMu.lean#L34-L37

import Definitions.hex_58.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FullToGlIsSelfAdjoint
import Definitions.hex_1d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralUnitaryGroupTransitiveNormOneVectorsStatement
import Definitions.hex_45.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryActLiftHermitianBlockMemIntegralUnitaryMu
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
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.Step
variable {r : ℕ} {E : Type} [Field E]

theorem GlobalTheory.JR.Step.embHom_last_last (M : Matrix (Fin r) (Fin r) E) :
    embHom r E M (Fin.last r) (Fin.last r) = 1 := by sorry
