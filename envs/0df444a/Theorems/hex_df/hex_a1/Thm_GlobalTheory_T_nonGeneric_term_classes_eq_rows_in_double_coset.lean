-- Prove2me | Theorems.hex_df.hex_a1.Thm_GlobalTheory_T_nonGeneric_term_classes_eq_rows_in_double_coset
-- name    : GlobalTheory.T.nonGeneric_term_classes_eq_rows_in_double_coset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:40:11.139239+00:00
-- url     : https://prove2.me/theorems/dfa1f553-3ff0-523f-b96f-0314375a4231
-- title:
--   T: non Generic term classes eq rows in double coset
-- statement:
--   The T construction uses the non Generic term classes eq rows in double coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NonGenericTermClassesEqRowsInDoubleCosetStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NonGenericTermClassesEqRowsInDoubleCosetStatement.lean#L10-L11

import Mathlib
import Definitions.hex_77.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericTermClassesEqRowsInDoubleCoset
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_12.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericTermClassesEqRowsInDoubleCosetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonGeneric_term_classes_eq_rows_in_double_coset : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ConcTie X Y → ClsRow (Y.tO u u').ngSet (clsOf Y u u') := by sorry
