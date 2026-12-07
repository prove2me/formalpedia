-- Prove2me | Theorems.hex_e1.hex_a0.Thm_GlobalTheory_invertible_ideal_eq_of_not_le_maximal_mul
-- name    : GlobalTheory.invertible_ideal_eq_of_not_le_maximal_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:21:36.827576+00:00
-- url     : https://prove2.me/theorems/e1a049a5-0195-58e1-a2fa-5ec64ca06f39
-- title:
--   Global Theory: invertible ideal eq of not le maximal mul
-- statement:
--   The Global Theory construction uses the invertible ideal eq of not le maximal mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvertibleIdealEqOfNotLeMaximalMul.lean#L16-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvertibleIdealEqOfNotLeMaximalMul.lean#L16-L46

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_bf.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvertibleIdealEqOfNotLeMaximalMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory

theorem GlobalTheory.invertible_ideal_eq_of_not_le_maximal_mul (A : Type) [CommRing A] (I N : Ideal A) :
    Module.Invertible A ↥I → N ≤ I → (∀ m : Ideal A, m.IsMaximal → ¬ N ≤ m * I) → N = I := by sorry
