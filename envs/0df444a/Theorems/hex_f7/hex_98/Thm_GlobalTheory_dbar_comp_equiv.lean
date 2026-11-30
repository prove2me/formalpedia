-- Prove2me | Theorems.hex_f7.hex_98.Thm_GlobalTheory_dbar_comp_equiv
-- name    : GlobalTheory.dbar_comp_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T22:14:56.309154+00:00
-- url     : https://prove2.me/theorems/f79888b8-a434-4610-a761-87804a729792
-- title:
--   Global Theory: dbar comp equiv
-- statement:
--   The Global Theory construction uses the dbar comp equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/DbarSolveComplexTorus.lean#L40-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/DbarSolveComplexTorus.lean#L40-L50

import Mathlib
import Definitions.hex_60.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorusEllipticSystemSolvableStatement
import Definitions.hex_74.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DbarSolveComplexTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix
open scoped ContDiff BigOperators Real
open GlobalTheory

theorem GlobalTheory.dbar_comp_equiv {n g : ℕ} (T : (Fin n → ℝ) ≃L[ℝ] (Fin g → ℂ)) (h : (Fin g → ℂ) → ℂ)
    (x : Fin n → ℝ) (u v : Fin g → ℂ) :
    ∑ k, ((T.symm u k : ℂ) + I * (T.symm v k : ℂ)) * fderiv ℝ (h ∘ T) x (Pi.single k 1) =
      fderiv ℝ h (T x) u + I * fderiv ℝ h (T x) v := by sorry
