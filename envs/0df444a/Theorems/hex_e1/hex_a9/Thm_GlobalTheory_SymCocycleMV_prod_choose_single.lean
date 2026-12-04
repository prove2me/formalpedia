-- Prove2me | Theorems.hex_e1.hex_a9.Thm_GlobalTheory_SymCocycleMV_prod_choose_single
-- name    : GlobalTheory.SymCocycleMV.prod_choose_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:22:46.530767+00:00
-- url     : https://prove2.me/theorems/e1a94f0e-ce3f-5859-8d24-53db906272c1
-- title:
--   Sym Cocycle MV: prod choose single
-- statement:
--   The Sym Cocycle MV construction uses the prod choose single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L43-L48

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

theorem GlobalTheory.SymCocycleMV.prod_choose_single {d : ℕ} (y : Fin d →₀ ℕ) (i : Fin d) (q : ℕ) :
    ∏ k, (y k).choose (Finsupp.single i q k) = (y i).choose q := by sorry
