-- Prove2me | Theorems.hex_dc.hex_30.Thm_GlobalTheory_T_two_le_hermitianRank_and_hostDegree_eq
-- name    : GlobalTheory.T.two_le_hermitianRank_and_hostDegree_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T20:49:40.473417+00:00
-- url     : https://prove2.me/theorems/dc308266-c566-5439-9ffe-6adc315819c2
-- title:
--   T: two le hermitian Rank and host Degree eq
-- statement:
--   The T construction uses the two le hermitian Rank and host Degree eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLeHermitianRankAndHostDegreeEqStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLeHermitianRankAndHostDegreeEqStatement.lean#L8-L9

import Mathlib
import Definitions.hex_69.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLeHermitianRankAndHostDegreeEq
import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLeHermitianRankAndHostDegreeEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.two_le_hermitianRank_and_hostDegree_eq : ∀ D : D7, 2 ≤ D.R.r ∧ ReciprocityTheory.ChartRestriction.G.FD.fdeg D.host.E = D.R.f := by sorry
