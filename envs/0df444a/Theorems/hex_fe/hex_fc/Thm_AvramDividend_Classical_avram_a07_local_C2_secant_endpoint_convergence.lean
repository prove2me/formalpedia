-- Prove2me | Theorems.hex_fe.hex_fc.Thm_AvramDividend_Classical_avram_a07_local_C2_secant_endpoint_convergence
-- name    : AvramDividend.Classical.avram_a07_local_C2_secant_endpoint_convergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:00:28.27966+00:00
-- url     : https://prove2.me/theorems/fefcff77-75e1-585a-82cd-06de82620bd4
-- title:
--   Local smooth secant convergence including the diagonal
-- statement:
--   Secant slopes converge to the limiting secant or derivative at equal endpoints whenever the limiting endpoints lie inside a C2 interval.
-- source:
--   A07 compact Gaussian stopped Ito–Stieltjes mesh proof

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter Set
open scoped Topology

theorem AvramDividend.Classical.avram_a07_local_C2_secant_endpoint_convergence (v : ℝ → ℝ) (a b : ℝ)
    (hv : ContDiffOn ℝ 2 v (Ioo a b))
    (p r : ℕ → ℝ) (P R : ℝ)
    (hord : ∀ n, r n ≤ p n) (hPR : R ≤ P)
    (hP : P ∈ Ioo a b) (hR : R ∈ Ioo a b)
    (hp : Tendsto p atTop (𝓝 P)) (hr : Tendsto r atTop (𝓝 R)) :
    let Q : ℝ → ℝ → ℝ := fun x y =>
      if x = y then deriv v x else (v x - v y) / (x - y)
    Tendsto (fun n => Q (p n) (r n)) atTop (𝓝 (Q P R))  := by sorry
