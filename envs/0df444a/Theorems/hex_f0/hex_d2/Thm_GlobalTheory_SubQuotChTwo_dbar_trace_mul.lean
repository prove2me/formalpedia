-- Prove2me | Theorems.hex_f0.hex_d2.Thm_GlobalTheory_SubQuotChTwo_dbar_trace_mul
-- name    : GlobalTheory.SubQuotChTwo.dbar_trace_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:57:04.548116+00:00
-- url     : https://prove2.me/theorems/f0d29bff-0b75-54a6-8300-faa59fbe98ea
-- title:
--   Sub Quot Ch Two: dbar trace mul
-- statement:
--   The Sub Quot Ch Two construction uses the dbar trace mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcExtensionTraceChernForms.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcExtensionTraceChernForms.lean#L21-L32

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_77.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcExtensionTraceChernForms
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
open GlobalTheory GlobalTheory.SubQuotChTwo
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]
variable {m n : Type} [Fintype m] [Fintype n]

theorem GlobalTheory.SubQuotChTwo.dbar_trace_mul {X : V → Matrix n m ℂ} {Y : V → Matrix m n ℂ} {z : V}
    (hX : MContDiffAt 1 X z) (hY : MContDiffAt 1 Y z) (η : V) :
    dbar (fun x => (X x * Y x).trace) z η = (mdbar X z η * Y z).trace + (X z * mdbar Y z η).trace := by sorry
