-- Prove2me | Theorems.hex_f6.hex_51.Thm_GlobalTheory_KJInf_lft_one
-- name    : GlobalTheory.KJInf.lft_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:10:52.10142+00:00
-- url     : https://prove2.me/theorems/f6511afd-e1b2-5ed6-a936-b4477286a4ad
-- title:
--   KJInf: lft one
-- statement:
--   The KJInf construction uses the lft one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockSubstitutionIdentities.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockSubstitutionIdentities.lean#L62-L65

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

theorem GlobalTheory.KJInf.lft_one : lft (ι := ι) (a := a) (fun _ => 1) = AlgHom.id ℂ _ := by sorry
