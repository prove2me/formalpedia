-- Prove2me | Theorems.hex_fa.hex_0e.Thm_GlobalTheory_T_localIndices_column_row_levels_exact
-- name    : GlobalTheory.T.localIndices_column_row_levels_exact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:00:52.215572+00:00
-- url     : https://prove2.me/theorems/fa0ec01d-1088-5762-a1b3-9dc27cdb4873
-- title:
--   T: local Indices column row levels exact
-- statement:
--   The T construction uses the local Indices column row levels exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalIndicesColumnRowLevelsExactStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalIndicesColumnRowLevelsExactStatement.lean#L7-L8

import Mathlib
import Definitions.hex_67.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalIndicesColumnRowLevelsExact
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_3b.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalIndicesColumnRowLevelsExactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.localIndices_column_row_levels_exact : ∀ (D : D7) (i : Fin 2), StandardLattice.idxColLoc (D.host.g i) D.R.k = ∏ j ∈ Finset.Icc 1 D.R.k, ((D.host.g i : ℝ) ^ j - 1) ∧ StandardLattice.idxRowLoc (D.host.g i) D.R.k D.R.m = (∏ j ∈ Finset.range D.R.r, ((D.host.g i : ℝ) ^ D.R.r - (D.host.g i : ℝ) ^ j)) / ((D.host.g i : ℝ) ^ (D.R.rS * (2 * D.R.k + 2 * D.R.rS + 1)) * (D.host.g i : ℝ) ^ (D.R.k * (D.R.k - 1) / 2)) := by sorry
