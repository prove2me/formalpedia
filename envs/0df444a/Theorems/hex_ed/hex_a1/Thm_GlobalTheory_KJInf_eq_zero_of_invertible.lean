-- Prove2me | Theorems.hex_ed.hex_a1.Thm_GlobalTheory_KJInf_eq_zero_of_invertible
-- name    : GlobalTheory.KJInf.eq_zero_of_invertible
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:56:20.153255+00:00
-- url     : https://prove2.me/theorems/eda1b747-af4a-5304-973b-5b125cc0b8d2
-- title:
--   KJInf: eq zero of invertible
-- statement:
--   The KJInf construction uses the eq zero of invertible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockSubstitutionIdentities.lean#L120-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockSubstitutionIdentities.lean#L120-L132

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_00.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSubstitutionIdentities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KJInf
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.KJInf.eq_zero_of_invertible (F : PY ι a) (hF : ∀ y, IsInv y → evalAt y F = 0) : F = 0 := by sorry
