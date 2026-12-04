-- Prove2me | Theorems.hex_ea.hex_b2.Thm_GlobalTheory_OneFunctional_sqAct_eq_rnd_invTranspose
-- name    : GlobalTheory.OneFunctional.sqAct_eq_rnd_invTranspose
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:31.780019+00:00
-- url     : https://prove2.me/theorems/eab22ef3-d029-568e-a911-751a54f14cdd
-- title:
--   One Functional: sq Act eq rnd inv Transpose
-- statement:
--   The One Functional construction uses the sq Act eq rnd inv Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryIrrepCompConjIsoDual.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryIrrepCompConjIsoDual.lean#L12-L22

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_f1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryIrrepCompConjIsoDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
open GlobalTheory GlobalTheory.OneFunctional
open GlobalTheory.ValCmp

theorem GlobalTheory.OneFunctional.sqAct_eq_rnd_invTranspose (K : Type) [Field K] (n : ℕ) (lam : DomWeight n) (g : GL (Fin n) K) (f : MP K n) :
    sqAct K n lam g f = rnd K lam.detShift ((g : Matrix (Fin n) (Fin n) K)⁻¹).transpose f := by sorry
