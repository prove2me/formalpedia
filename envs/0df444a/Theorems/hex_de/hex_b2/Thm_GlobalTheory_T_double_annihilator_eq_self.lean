-- Prove2me | Theorems.hex_de.hex_b2.Thm_GlobalTheory_T_double_annihilator_eq_self
-- name    : GlobalTheory.T.double_annihilator_eq_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:24:38.217418+00:00
-- url     : https://prove2.me/theorems/deb24088-1c81-5300-83f9-cc61a55f9e1d
-- title:
--   T: double annihilator eq self
-- statement:
--   The T construction uses the double annihilator eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DoubleAnnihilatorEqSelfStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DoubleAnnihilatorEqSelfStatement.lean#L5-L6

import Mathlib
import Definitions.hex_9b.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleAnnihilatorEqSelf
import Definitions.hex_43.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleAnnihilatorEqSelfStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.double_annihilator_eq_self : ∀ (n : ℕ) [NeZero n] (X Y : Type) [AddCommGroup X] [Module (ZMod n) X] [Finite X] [AddCommGroup Y] [Module (ZMod n) Y] [Finite Y] (B : Y →ₗ[ZMod n] X →ₗ[ZMod n] ZMod n), Function.Injective B → Function.Injective B.flip → ∀ U : Submodule (ZMod n) X, (⨅ y ∈ (⨅ x ∈ U, LinearMap.ker (B.flip x)), LinearMap.ker (B y)) = U := by sorry
