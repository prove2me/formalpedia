-- Prove2me | Theorems.hex_ec.hex_48.Thm_UpperTheory_Esk_Fin0Aux_prod_near_one
-- name    : UpperTheory.Esk.Fin0Aux.prod_near_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:05:43.569224+00:00
-- url     : https://prove2.me/theorems/ec48f329-a4f0-5210-9126-ece73067bf00
-- title:
--   Fin0 Aux: prod near one
-- statement:
--   The Fin0 Aux construction uses the prod near one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/FiniteSystemProof.lean#L106-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/FiniteSystemProof.lean#L106-L119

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

theorem UpperTheory.Esk.Fin0Aux.prod_near_one (ν : Valuation ℂ ℝ≥0) (l : List ℂ) (h : ∀ y ∈ l, ν (y - 1) < 1) : ν (l.prod - 1) < 1 := by sorry
