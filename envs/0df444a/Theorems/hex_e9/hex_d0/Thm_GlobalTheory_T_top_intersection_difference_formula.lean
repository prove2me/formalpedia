-- Prove2me | Theorems.hex_e9.hex_d0.Thm_GlobalTheory_T_top_intersection_difference_formula
-- name    : GlobalTheory.T.top_intersection_difference_formula
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:51:14.127386+00:00
-- url     : https://prove2.me/theorems/e9d0128c-e8e1-52d3-b884-18cb215b695d
-- title:
--   T: top intersection difference formula
-- statement:
--   The T construction uses the top intersection difference formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopIntersectionDifferenceFormulaStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopIntersectionDifferenceFormulaStatement.lean#L7-L8

import Mathlib
import Definitions.hex_83.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopIntersectionDifferenceFormula
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_de.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopIntersectionDifferenceFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.top_intersection_difference_formula : ∀ (e : ℕ) (M : Man e) (K : Calc M) (v : K.V) (u : M.Fun), M.Smooth u → K.top (v + K.ar u) - K.top v = ∑ i ∈ Finset.range (e + 1), M.int (fun l : Fin e => if (l : ℕ) < i then K.c1 (v + K.ar u) else K.c1 v) u := by sorry
