-- Prove2me | Theorems.hex_e6.hex_69.Thm_Helfgott_integrable_expSum_sq_book
-- name    : Helfgott.integrable_expSum_sq_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T15:42:26.072851+00:00
-- url     : https://prove2.me/theorems/e66969a9-b8a1-5091-b88e-72971c77f932
-- title:
--   Integrability of the squared exponential sum
-- statement:
--   If $\sum_n |a_n| < \infty$ then $\alpha \mapsto |\sum_n a_n e(\alpha n)|^2$ is integrable against Haar measure on $\mathbb R/\mathbb Z$ (it is continuous and bounded by $(\sum_n |a_n|)^2$).
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/CircleMethod.lean: continuous_expTsum (integrability consequence)

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem integrable_expSum_sq_book {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    Integrable (fun α : AddCircle (1 : ℝ) => ‖expSum a α‖ ^ 2) AddCircle.haarAddCircle := by sorry

end Helfgott
