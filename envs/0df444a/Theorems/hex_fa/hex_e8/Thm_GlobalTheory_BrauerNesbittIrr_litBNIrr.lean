-- Prove2me | Theorems.hex_fa.hex_e8.Thm_GlobalTheory_BrauerNesbittIrr_litBNIrr
-- name    : GlobalTheory.BrauerNesbittIrr.litBNIrr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:19:46.601732+00:00
-- url     : https://prove2.me/theorems/fae8291c-0a36-50fe-a412-e75c6502dfe6
-- title:
--   Brauer Nesbitt Irr: lit BNIrr
-- statement:
--   The Brauer Nesbitt Irr construction uses the lit BNIrr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IrredOfCharpolyEq.lean#L139-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IrredOfCharpolyEq.lean#L139-L142

import Mathlib
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyMonoidAlgebraLiftEqOfCharpolyEq
import Definitions.hex_b7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrredOfCharpolyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
noncomputable section
open GlobalTheory GlobalTheory.BrauerNesbittIrr
open Matrix
variable {k Γ : Type} [Field k] [Group Γ] {a : ℕ}

theorem GlobalTheory.BrauerNesbittIrr.litBNIrr (Γ : Type) [Group Γ] : LitBNIrr Γ := by sorry
