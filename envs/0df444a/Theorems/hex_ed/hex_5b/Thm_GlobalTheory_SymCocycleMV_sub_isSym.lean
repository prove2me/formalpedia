-- Prove2me | Theorems.hex_ed.hex_5b.Thm_GlobalTheory_SymCocycleMV_sub_isSym
-- name    : GlobalTheory.SymCocycleMV.sub_isSym
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:20.653914+00:00
-- url     : https://prove2.me/theorems/ed5b6f50-78d2-5a5b-ae4a-36479cfbb751
-- title:
--   Sym Cocycle MV: sub is Sym
-- statement:
--   The Sym Cocycle MV construction uses the sub is Sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L189-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L189-L196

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

theorem GlobalTheory.SymCocycleMV.sub_isSym (n : Fin d →₀ ℕ) (c : (Fin d →₀ ℕ) → M) (g : M) (hsym : IsSym n c) :
    IsSym n (fun a => c a - (∏ i, (n i).choose (a i)) • g) := by sorry
