-- Prove2me | Theorems.hex_dc.hex_6c.Thm_UpperTheory_Esk_Fin0Aux_integral
-- name    : UpperTheory.Esk.Fin0Aux.integral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:05:36.92157+00:00
-- url     : https://prove2.me/theorems/dc6cac8d-a53b-5524-8c9c-0aedf43b3cf9
-- title:
--   Fin0 Aux: integral
-- statement:
--   The Fin0 Aux construction uses the integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/FiniteSystemProof.lean#L121-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/FiniteSystemProof.lean#L121-L201

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_1b.hex_5a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_FiniteSystemProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.Fin0Aux

theorem UpperTheory.Esk.Fin0Aux.integral {J : Type} [DecidableEq J] (ν : Valuation ℂ ℝ≥0) (L : Finset J) (S : Finset (J → ℂ))
    (a : (J → ℂ) → ℂ)
    (hB : ∀ W : List J, (∀ j ∈ L, 1 ≤ W.count j) → ν (∑ s ∈ S, a s * (W.map s).prod) ≤ 1)
    (t : J → ℂ) (ht : t ∈ S) (hat : a t ≠ 0) (htL : ∀ j ∈ L, t j ≠ 0) (j0 : J) : ν (t j0) ≤ 1 := by sorry
