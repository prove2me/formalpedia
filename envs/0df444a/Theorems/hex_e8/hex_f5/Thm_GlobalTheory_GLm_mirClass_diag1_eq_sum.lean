-- Prove2me | Theorems.hex_e8.hex_f5.Thm_GlobalTheory_GLm_mirClass_diag1_eq_sum
-- name    : GlobalTheory.GLm.mirClass_diag1_eq_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:23:45.323051+00:00
-- url     : https://prove2.me/theorems/e8f500e6-700c-5b03-a601-d7049cee3f4e
-- title:
--   GLm: mir Class diag1 eq sum
-- statement:
--   The GLm construction uses the mir Class diag1 eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicClassFunBlockDiagonalEqSumDerivatives.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicClassFunBlockDiagonalEqSumDerivatives.lean#L22-L27

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_66.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicConjInvariantEqSumInducedDerivativesStatement
import Definitions.hex_a3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionBlockDiagEqHarishChandraGelfanStatement
import Definitions.hex_cb.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClassFunctionBernsteinZelevinskyDerivativeStatement
import Definitions.hex_87.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicClassFunBlockDiagonalEqSumDerivatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm

theorem GlobalTheory.GLm.mirClass_diag1_eq_sum : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ) , ψ ≠ 1 → ∀ (k : ℕ) (F : Gn g (k + 1) → ℂ), IsMirClass F → ∀ h : Gn g k, F (diag1 h (k + 1)) = ∑ i ∈ Finset.range (k + 1), hc i (k - i) (der ψ i F) (gg ψ (k - i)) k h := by sorry
