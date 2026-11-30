-- Prove2me | Theorems.hex_ed.hex_9a.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_path_index_finite
-- name    : Formalism.InvariantFactorPaths.GelfandTsetlinBases.path_index_finite
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:35:25.449472+00:00
-- url     : https://prove2.me/theorems/ed9ad720-deba-4823-92f4-7cc0e834a2bd
-- title:
--   Gelfand Tsetlin Bases: path index finite
-- statement:
--   The Gelfand Tsetlin Bases construction uses the path index finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/JacobiPathWeights/JacobiMinorProofs/IndexWeightsDominance.lean#L688-L718
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/JacobiPathWeights/JacobiMinorProofs/IndexWeightsDominance.lean#L688-L718

import Mathlib
import Definitions.hex_69.hex_a5.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_IndexWeightsDominance
import Definitions.hex_44.hex_fb.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_LeIffLtColHeight
import Definitions.hex_d5.hex_28.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_PathProductHighestWeight
import Definitions.hex_17.hex_f0.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_IndexWeightsDominance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.GelfandTsetlinBases
open A3comb

theorem Formalism.InvariantFactorPaths.GelfandTsetlinBases.path_index_finite : PathIdxFinite := by sorry
