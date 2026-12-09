-- Prove2me | Theorems.hex_db.hex_fb.Thm_Noba2021_Bridges_distinctBarrierMeasureSupport
-- name    : Noba2021.Bridges.distinctBarrierMeasureSupport
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:13:04.641478+00:00
-- url     : https://prove2.me/theorems/dbfb7ae3-8ef3-595a-afc7-48112d55ce4d
-- title:
--   Disjoint Stieltjes support for distinct barriers
-- statement:
--   Opposite regulator measures supported on distinct contact sets with no negative-time mass are mutually singular, with each concentrated on the corresponding nonnegative contact set.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set
set_option autoImplicit false

theorem Noba2021.Bridges.distinctBarrierMeasureSupport (μ ν : Measure ℝ) (y : ℝ → ℝ) (hy : Measurable y) (a : ℝ)
    (ha : 0 < a) (hband : ∀ t, y t ∈ Icc 0 a)
    (hμneg : μ (Iio 0) = 0) (hνneg : ν (Iio 0) = 0)
    (hμ : μ {t | y t < a} = 0) (hν : ν {t | 0 < y t} = 0) :
    μ {t | 0 ≤ t ∧ y t = a}ᶜ = 0 ∧ ν {t | 0 ≤ t ∧ y t = 0}ᶜ = 0 ∧ μ ⟂ₘ ν := by sorry
