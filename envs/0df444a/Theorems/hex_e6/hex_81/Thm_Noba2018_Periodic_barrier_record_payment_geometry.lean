-- Prove2me | Theorems.hex_e6.hex_81.Thm_Noba2018_Periodic_barrier_record_payment_geometry
-- name    : Noba2018.Periodic.barrier_record_payment_geometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:13:31.033439+00:00
-- url     : https://prove2.me/theorems/e68161d6-a7eb-50cb-b181-6900c54d7c1e
-- title:
--   Pathwise geometry of periodic barrier payments
-- statement:
--   Use finite observation prefixes to identify the payment with excess over the barrier and the postpayment reserve with the minimum of the barrier and available reserve.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem Noba2018.Periodic.barrier_record_payment_geometry {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (x b : ℝ)
    (T : ℕ → Ω → ℝ≥0) (ω : Ω) (hmono : StrictMono (fun n => T n ω)) :
    (∀ n, paidBefore T (barrierPayments L x b T) (T n ω) ω = barrierRecord L x b T ω n) ∧
    (∀ n, paid T (barrierPayments L x b T) (T n ω) ω = barrierRecord L x b T ω (n+1)) ∧
    (∀ n, barrierPayments L x b T n ω = max 0
      (available L x T (barrierPayments L x b T) n ω-b)) ∧
    (∀ n, reserve L x T (barrierPayments L x b T) (T n ω) ω =
      min b (available L x T (barrierPayments L x b T) n ω)) := by sorry
