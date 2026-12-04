-- Prove2me | Theorems.hex_ed.hex_85.Thm_GlobalTheory_SymCocycleMV_exists_smul_eq
-- name    : GlobalTheory.SymCocycleMV.exists_smul_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:02.308877+00:00
-- url     : https://prove2.me/theorems/ed856052-038b-5462-b8ec-c68b4366de8a
-- title:
--   Sym Cocycle MV: exists smul eq
-- statement:
--   The Sym Cocycle MV construction uses the exists smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L170-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L170-L187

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
variable {p : ℕ} [hp : Fact p.Prime] {M : Type} [AddCommGroup M] {d : ℕ}

theorem GlobalTheory.SymCocycleMV.exists_smul_eq (hdiv : ∀ m : M, ∃ m', p • m' = m)
    (hu : ∀ k : ℕ, Nat.Coprime k p → Function.Bijective fun m : M => k • m) :
    ∀ k : ℕ, 0 < k → ∀ m : M, ∃ g : M, k • g = m := by sorry
