-- Prove2me | Theorems.hex_e9.hex_f7.Thm_GlobalTheory_NefComparisonAlg_abs_tsum_geom_le
-- name    : GlobalTheory.NefComparisonAlg.abs_tsum_geom_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:54:53.49559+00:00
-- url     : https://prove2.me/theorems/e9f72756-78a5-5830-91be-31fe3901cc12
-- title:
--   Nef Comparison Alg: abs tsum geom le
-- statement:
--   The Nef Comparison Alg construction uses the abs tsum geom le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorAlgebraicStatement.lean#L13-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorAlgebraicStatement.lean#L13-L33

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_79.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorAlgebraicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula
open Finset
open GlobalTheory GlobalTheory.NefComparisonAlg
open Formalism.MainNotions.WeightThresholdDefs

theorem GlobalTheory.NefComparisonAlg.abs_tsum_geom_le {ι : Type*} [Finite ι] (F : ι → ℝ) (s : ℕ → ι) (a r d : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    |a * (∑' n : ℕ, r ^ (n + 1) * F (s n)) / d| ≤ ∑' n : ℕ, |a * r ^ (n + 1) * F (s n) / d| := by sorry
