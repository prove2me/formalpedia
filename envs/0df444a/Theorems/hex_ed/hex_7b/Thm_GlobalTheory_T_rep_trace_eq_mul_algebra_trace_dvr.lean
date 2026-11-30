-- Prove2me | Theorems.hex_ed.hex_7b.Thm_GlobalTheory_T_rep_trace_eq_mul_algebra_trace_dvr
-- name    : GlobalTheory.T.rep_trace_eq_mul_algebra_trace_dvr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:33:17.674172+00:00
-- url     : https://prove2.me/theorems/ed7b5065-f69e-46ad-af2d-2f5bb4eeefce
-- title:
--   T: rep trace eq mul algebra trace dvr
-- statement:
--   The T construction uses the rep trace eq mul algebra trace dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepTraceEqMulAlgebraTraceDvrStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepTraceEqMulAlgebraTraceDvrStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fc.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepTraceEqMulAlgebraTraceDvr
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_7b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepTraceEqMulAlgebraTraceDvrStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rep_trace_eq_mul_algebra_trace_dvr : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (N h : ℕ) (ρ : Λ →+* Matrix (Fin h) (Fin h) O), (∀ a, (ρ a).trace = (N : O) * padicToO p O (Algebra.trace ℤ_[p] Λ a)) → ∀ τ : Λ →+* O, Module.finrank C (eig C (⇑ρ) τ) = N := by sorry
