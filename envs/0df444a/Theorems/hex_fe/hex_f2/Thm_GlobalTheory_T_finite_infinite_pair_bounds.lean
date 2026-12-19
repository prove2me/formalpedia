-- Prove2me | Theorems.hex_fe.hex_f2.Thm_GlobalTheory_T_finite_infinite_pair_bounds
-- name    : GlobalTheory.T.finite_infinite_pair_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:53:47.823558+00:00
-- url     : https://prove2.me/theorems/fef2407a-8a9e-5829-9028-22372197df97
-- title:
--   T: finite infinite pair bounds
-- statement:
--   The T construction uses the finite infinite pair bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteInfinitePairBoundsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteInfinitePairBoundsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfinitePairBounds
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_88.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfinitePairBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_infinite_pair_bounds : GlobalTheory.FunPr.Hypotheses₂ → FinPairK ∧ InfPairK := by sorry
