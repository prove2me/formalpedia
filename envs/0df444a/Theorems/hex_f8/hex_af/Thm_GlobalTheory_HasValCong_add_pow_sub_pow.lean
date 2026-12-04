-- Prove2me | Theorems.hex_f8.hex_af.Thm_GlobalTheory_HasValCong_add_pow_sub_pow
-- name    : GlobalTheory.HasValCong.add_pow_sub_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:09:54.180433+00:00
-- url     : https://prove2.me/theorems/f8afc1ba-9ed5-5b69-a0a9-86053e34d0bb
-- title:
--   Has Val Cong: add pow sub pow
-- statement:
--   The Has Val Cong construction uses the add pow sub pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasPAdicPowerSeriesValueSubMemPdIdeal.lean#L65-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasPAdicPowerSeriesValueSubMemPdIdeal.lean#L65-L84

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_80.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPAdicPowerSeriesValueSubMemPdIdeal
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
open GlobalTheory GlobalTheory.HasValCong
open scoped Nat
variable {B : Type} [CommRing B]

theorem GlobalTheory.HasValCong.add_pow_sub_pow (p : ℕ) (hp : p.Prime)
    (hu : ∀ n : ℕ, Nat.Coprime n p → IsUnit (n : B)) (J : Ideal B)
    (hJ : ∀ x ∈ J, ∃ y ∈ J, x ^ p = p * y) (a j : B) (hj : j ∈ J) (n : ℕ) :
    ∃ y ∈ J, (a + j) ^ n - a ^ n = (n : B) * y := by sorry
