-- Prove2me | Theorems.hex_ed.hex_ba.Thm_GlobalTheory_HermFrame_secondForm_smul_vec
-- name    : GlobalTheory.HermFrame.secondForm_smul_vec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:56:15.208884+00:00
-- url     : https://prove2.me/theorems/edbac34b-d788-5d24-80d7-71323100431a
-- title:
--   Herm Frame: second Form smul vec
-- statement:
--   The Herm Frame construction uses the second Form smul vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtTraceNonnegOfPosFrame.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtTraceNonnegOfPosFrame.lean#L20-L22

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_05.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceNonnegOfPosFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.HermFrame
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]

theorem GlobalTheory.HermFrame.secondForm_smul_vec (H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ) (z : V) (c : ℂ) (ξ : V) :
    secondForm H z (c • ξ) = c • secondForm H z ξ := by sorry
