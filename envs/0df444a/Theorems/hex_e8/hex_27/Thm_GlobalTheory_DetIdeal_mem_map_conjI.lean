-- Prove2me | Theorems.hex_e8.hex_27.Thm_GlobalTheory_DetIdeal_mem_map_conjI
-- name    : GlobalTheory.DetIdeal.mem_map_conjI
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:50:52.52288+00:00
-- url     : https://prove2.me/theorems/e8278358-c74e-5112-af82-44c9905bd143
-- title:
--   Det Ideal: mem map conj I
-- statement:
--   The Det Ideal construction uses the mem map conj I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DetIdealSelfDualLatticeAndInterStandard.lean#L248-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DetIdealSelfDualLatticeAndInterStandard.lean#L248-L277

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_e4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetIdealSelfDualLatticeAndInterStandard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetIdeal
open NumberField Formalism.L2.Pj GlobalTheory.BetaEx
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E]

theorem GlobalTheory.DetIdeal.mem_map_conjI (J : Ideal (𝓞 E)) (x : E) :
    x ∈ Submodule.map (Algebra.linearMap (𝓞 E) E) (GlobalTheory.SW.conjI J) ↔
      IsCMField.complexConj E x ∈ Submodule.map (Algebra.linearMap (𝓞 E) E) J := by sorry
