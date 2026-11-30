-- Prove2me | solution 1 for EscapeCriterion.escape_tendsto_atTop
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T23:19:16.242703+00:00
-- url     : https://prove2.me/submissions/fafa9c5c-c203-4e64-b001-0c73f4e05a57

-- Sol generated from Novelty/EscapeCriterionIteration.lean
import Mathlib
import Definitions.hex_28.hex_03.Def_Novelty_EscapeCriterionIteration
import Definitions.hex_a6.hex_fd.Def_Novelty_MandelbrotQuadraticEscape
import Theorems.hex_b4.hex_05.Thm_EscapeCriterion_escape_norm_growth
import Theorems.hex_8e.hex_58.Thm_EscapeCriterion_two_le_escapeRadius

/-!
# A formally specified escape-time test for the quadratic family

This file strengthens the escape estimates of `Novelty.MandelbrotQuadraticEscape`
(where divergence of the *critical* orbit is proved only under the a priori hypothesis
`2 < ‖c‖`) into a **complete escape criterion for arbitrary orbits** of `f_c(z) = z² + c`:

* `escapeRadius c = max 2 ‖c‖` is the standard escape radius.
* `escape_norm_growth`: once an orbit point strictly exceeds the escape radius, the whole
  forward orbit stays in the escaping region and grows geometrically,
  `(‖z‖ - 1)^n * ‖z‖ ≤ ‖orbit c z n‖`, with ratio `‖z‖ - 1 > 1`.
* `escape_tendsto_atTop`: hence the orbit norm tends to infinity — crossing the escape
  radius *once* certifies divergence.
* `escape_time_bound`: an **effective** escape time: an explicit number of iterations after
  which the orbit provably exceeds a prescribed threshold `B`.
* `bounded_iff_never_escapes`: soundness *and* completeness of the escape-time test:
  an orbit is bounded iff it never crosses the escape radius.
* `mem_Mandelbrot_iff`: `c ∈ M ↔ ∀ n, ‖critOrbit c n‖ ≤ 2` — the radius-`2` test used by
  every Mandelbrot renderer, now a theorem rather than a heuristic.
* `escapeRadius_sharp`: the radius `2` cannot be lowered (witness `c = -2`).
* Topological payoff: `Mandelbrot_eq_iInter`, `isClosed_Mandelbrot`, `isCompact_Mandelbrot`:
  the dynamical estimate converts the escape-time algorithm into the statement that `M`
  is a nested intersection of closed test sets, hence compact.
-/

open EscapeCriterion

open Filter MandelbrotEscape
open scoped Topology

/-! ## Orbits of arbitrary starting points -/







/-! ## The escape radius and the one-step growth estimate -/






/-! ## The strengthened growth theorem and divergence -/





/-! ## Soundness and completeness of the escape-time test -/




/-! ## The radius-2 test for the Mandelbrot set -/



/-! ## Sharpness of the radius `2` -/




/-! ## Topological consequences: the escape-time test sets -/









/-!
## Lab Notes (experimental data behind the statements above)

Floating-point experiments performed before formalisation (see `ComputationalEvidence.md`
in the project root for the full protocol); these guided, but do not constitute, the proofs.

* 20 000 random pairs `(c, z₀) ∈ ([-3,3]²)²`: every orbit that crossed `max(2, ‖c‖)` had
  `‖z‖ > 10⁶` within 50 further iterations — 0 counterexamples to
  `tendsto_atTop_of_exists_escape`.
* 20 000 random escaping points: 0 violations of the one-step bound
  `‖z² + c‖ ≥ (‖z‖ - 1)‖z‖` (`qmap_norm_ge_mul`).
* 20 000 random `c` with `‖c‖ ≤ 2`: every critical orbit that exceeded `2` diverged
  (0 counterexamples to `mem_Mandelbrot_iff`).
* Growth is *much* faster than the geometric bound: for `c = 0.3 + 0.1i`, `z₀ = 2.5`,
  the orbit norms are `2.5, 6.55, 43.2, 1.87·10³, 3.49·10⁶` against the certified lower
  bounds `2.5, 3.75, 5.63, 8.44, 12.66`. This gap is exactly what
  `Novelty.EscapeDoublyExponential.log_norm_orbit_sub_one_ge` closes.
* Sharpness: the orbit of `c = -2` is `0, -2, 2, 2, …`, bounded with norm exactly `2`
  (`escapeRadius_sharp`); no radius below `2` yields a sound test.
-/
open EscapeCriterion in
theorem solution(c z : ℂ) (hz : escapeRadius c < ‖z‖) :
    Filter.Tendsto (fun n => ‖orbit c z n‖) Filter.atTop Filter.atTop := by
  have h2z : (2 : ℝ) < ‖z‖ := lt_of_le_of_lt (two_le_escapeRadius c) hz
  have hg : Filter.Tendsto (fun n : ℕ => (‖z‖ - 1) ^ n * ‖z‖) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const (by linarith)
      (tendsto_pow_atTop_atTop_of_one_lt (by linarith))
  exact tendsto_atTop_mono (fun n => (escape_norm_growth c z hz n).2) hg
