-- Prove2me | Theorems.hex_f3.hex_6b.Thm_P2M_GlobalTheory_BaseModule_relIndex_mul_measure__1c8eb3af4fe8
-- name    : P2M_GlobalTheory_BaseModule_relIndex_mul_measure__1c8eb3af4fe8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:33:06.206261+00:00
-- url     : https://prove2.me/theorems/f36b6eb5-eae1-5de5-9484-d08ef17d2f2b
-- title:
--   P2 M Global Theory Base Module rel Index mul measure  1c8eb3af4fe8: P2 M Global Theory Base Module rel Index mul measure  1c8eb3af4fe8
-- statement:
--   The P2 M Global Theory Base Module rel Index mul measure  1c8eb3af4fe8 construction uses the P2 M Global Theory Base Module rel Index mul measure  1c8eb3af4fe8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RelIndexMulMeasure.lean#L16-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RelIndexMulMeasure.lean#L16-L47

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_bd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_T2SpaceOfIsNonarchimedeanLocalFieldFlagMeasures
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_ac.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsEqZpowMulUnit
import Definitions.hex_a8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexMulMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical NNReal
open GlobalTheory GlobalTheory.BaseModule

theorem P2M_GlobalTheory_BaseModule_relIndex_mul_measure__1c8eb3af4fe8 {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (H L : Subgroup G) (hHL : H ≤ L) [(H.subgroupOf L).FiniteIndex]
    (hH : MeasurableSet (H : Set G)) (μ : Measure G) [μ.IsMulLeftInvariant] :
    (H.relIndex L : ENNReal) * μ H = μ L := by sorry

alias «GlobalTheory».«BaseModule».«relIndex_mul_measure'» := P2M_GlobalTheory_BaseModule_relIndex_mul_measure__1c8eb3af4fe8
