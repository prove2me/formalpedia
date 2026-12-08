-- Prove2me | Theorems.hex_ff.hex_9f.Thm_Noba2018_Periodic_paid_path_geometry
-- name    : Noba2018.Periodic.paid_path_geometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:36.170546+00:00
-- url     : https://prove2.me/theorems/ff9f87a9-d233-57b9-b5f3-d301461c7462
-- title:
--   Path limits of actual cumulative periodic payments
-- statement:
--   The periodic cumulative dividend sum is right-continuous. Its left limit at an observation excludes that observation payment, and it is nondecreasing when each payment is nonnegative.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- Local path facts for the actual observation-indexed finite sum. Right limits
include a payment at the current observation; left limits exclude it. -/

theorem Noba2018.Periodic.paid_path_geometry {Ω : Type*} (T : ℕ → Ω → ℝ≥0)
    (a : ℕ → Ω → ℝ) (ω : Ω)
    (hfirst : 0 < T 0 ω) (hmono : StrictMono (fun n => T n ω))
    (htop : Tendsto (fun n => T n ω) atTop atTop) :
    (∀ t, ContinuousWithinAt (fun s => paid T a s ω) (Ici t) t) ∧
    (∀ n, Tendsto (fun s => paid T a s ω) (𝓝[<] (T n ω))
      (𝓝 (paidBefore T a (T n ω) ω))) ∧
    ((∀ n, 0 ≤ a n ω) → Monotone (fun s => paid T a s ω)) := by sorry
