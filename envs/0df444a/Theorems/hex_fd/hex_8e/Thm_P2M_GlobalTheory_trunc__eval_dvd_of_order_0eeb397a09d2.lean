-- Prove2me | Theorems.hex_fd.hex_8e.Thm_P2M_GlobalTheory_trunc__eval_dvd_of_order_0eeb397a09d2
-- name    : P2M_GlobalTheory_trunc__eval_dvd_of_order_0eeb397a09d2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:15.606487+00:00
-- url     : https://prove2.me/theorems/fd8e64e9-3426-5e6f-bb34-e0ce36e6ac69
-- title:
--   P2 M Global Theory trunc  eval dvd of order 0eeb397a09d2: P2 M Global Theory trunc  eval dvd of order 0eeb397a09d2
-- statement:
--   The P2 M Global Theory trunc  eval dvd of order 0eeb397a09d2 construction uses the P2 M Global Theory trunc  eval dvd of order 0eeb397a09d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowDvdEvalTruncOfHighOrder.lean#L6-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowDvdEvalTruncOfHighOrder.lean#L6-L51

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_27.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdEvalTruncOfHighOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory

theorem P2M_GlobalTheory_trunc__eval_dvd_of_order_0eeb397a09d2 :
    ∀ (p : ℕ) (B : Type) [CommRing B] (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → B),
      (∀ i, ∃ N : ℕ, (p : B) ∣ z i ^ N) → ∃ L : ℕ, ∀ (k : ℕ) (h : MvPowerSeries σ B),
        (∀ α : σ →₀ ℕ, α.degree < L * k → coeff α h = 0) →
          ∀ n : σ →₀ ℕ, (p : B) ^ k ∣ MvPolynomial.eval z (trunc' B n h) := by sorry

alias «GlobalTheory».«trunc'_eval_dvd_of_order» := P2M_GlobalTheory_trunc__eval_dvd_of_order_0eeb397a09d2
