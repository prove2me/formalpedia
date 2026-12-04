-- Prove2me | Theorems.hex_f3.hex_de.Thm_GlobalTheory_SymCocycleMV_choose_pow_modEq
-- name    : GlobalTheory.SymCocycleMV.choose_pow_modEq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:40:48.194376+00:00
-- url     : https://prove2.me/theorems/f3defb19-ad44-5626-b14b-c11245c401cb
-- title:
--   Sym Cocycle MV: choose pow mod Eq
-- statement:
--   The Sym Cocycle MV construction uses the choose pow mod Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L8-L16

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSmulProdChoose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
open GlobalTheory GlobalTheory.SymCocycleMV

theorem GlobalTheory.SymCocycleMV.choose_pow_modEq (p : ℕ) [hp : Fact p.Prime] : ∀ (j x : ℕ), x.choose (p ^ j) ≡ x / p ^ j [MOD p]
  := by sorry
