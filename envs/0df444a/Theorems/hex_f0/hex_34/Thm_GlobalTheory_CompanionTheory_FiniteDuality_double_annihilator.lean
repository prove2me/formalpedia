-- Prove2me | Theorems.hex_f0.hex_34.Thm_GlobalTheory_CompanionTheory_FiniteDuality_double_annihilator
-- name    : GlobalTheory.CompanionTheory.FiniteDuality.double_annihilator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:06:48.319785+00:00
-- url     : https://prove2.me/theorems/f034a1ee-655e-54e7-8005-6bf06498663f
-- title:
--   Finite Duality: double annihilator
-- statement:
--   The Finite Duality construction uses the double annihilator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DoubleAnnihilatorEqSelf.lean#L32-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DoubleAnnihilatorEqSelf.lean#L32-L87

import Mathlib
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
import Definitions.hex_9b.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleAnnihilatorEqSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FiniteDuality

theorem GlobalTheory.CompanionTheory.FiniteDuality.double_annihilator (n : ℕ) [NeZero n] (X Y : Type) [AddCommGroup X] [Module (ZMod n) X]
    [Finite X] [AddCommGroup Y] [Module (ZMod n) Y] [Finite Y]
    (B : Y →ₗ[ZMod n] X →ₗ[ZMod n] ZMod n) (hB : Function.Injective B)
    (hB' : Function.Injective B.flip) (U : Submodule (ZMod n) X) :
    (⨅ y ∈ (⨅ x ∈ U, LinearMap.ker (B.flip x)), LinearMap.ker (B y)) = U := by sorry
