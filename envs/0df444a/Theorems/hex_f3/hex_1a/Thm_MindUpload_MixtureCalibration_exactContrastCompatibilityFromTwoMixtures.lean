-- Prove2me | Theorems.hex_f3.hex_1a.Thm_MindUpload_MixtureCalibration_exactContrastCompatibilityFromTwoMixtures
-- name    : MindUpload.MixtureCalibration.exactContrastCompatibilityFromTwoMixtures
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T18:37:27.328411+00:00
-- url     : https://prove2.me/theorems/f31a0969-8a09-56d2-b0f9-6a6248fe7e7d
-- title:
--   Exact contrast compatibility from two noisy mixtures of the same components
-- statement:
--   Consider two acquisition or readout settings that mix the same two components at different known proportions. The deviations $x$ and $y$ of the component values from a candidate calibration can be arbitrary real numbers. In one setting the fraction associated with the first component is $p$; in the other it is $q$. The corresponding residuals $px+(1-p)y$ and $qx+(1-q)y$ are only known to have absolute values at most $e$ and $f$, respectively. Here $e,f\ge0$, and a mixture in the application has $p,q\in[0,1]$.
--
--   For a proposed component contrast $T$, prove that there are compatible deviations with $x-y=T$ if and only if
--   $$ |(p-q)T|\le e+f. $$
--   In particular, when $p\ne q$ the entire compatible set is the closed interval of radius $(e+f)/|p-q|$ about zero. Its boundaries are attained, not merely approached. When $p=q$, the two residual constraints cannot rule out any contrast. For example, $p=3/4$, $q=1/4$, $e=1/10$ and $f=1/5$ permit contrasts with absolute value at most $3/5$. This audit isolates the effect of insufficiently distinct mixture proportions. The residual limits are deterministic, not confidence levels. The model assumes fixed, exact mixture weights and does not cover nonlinear readouts or component-wise priors.
-- source:
--   https://mind-upload.com/history.html

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MindUpload.MixtureCalibration

theorem exactContrastCompatibilityFromTwoMixtures (p q e f T : ℝ)
    (he : 0 ≤ e) (hf : 0 ≤ f) :
    (∃ x y : ℝ, x-y = T ∧ |p*x+(1-p)*y| ≤ e ∧ |q*x+(1-q)*y| ≤ f) ↔
    |(p-q)*T| ≤ e+f := by sorry

end MindUpload.MixtureCalibration
