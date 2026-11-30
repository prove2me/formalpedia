-- Prove2me | Theorems.hex_ba.hex_9a.Thm_Spike_Gradient_geometric_relativeEdge
-- name    : Spike.Gradient.geometric_relativeEdge
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T00:06:57.683214+00:00
-- url     : https://prove2.me/theorems/ba9a7432-de0f-43d3-b20a-073157b91242
-- title:
--   Exact relative edge excess of a geometric density.
-- statement:
--   **Exact relative edge excess of a geometric density.**  The apparent
--   left-edge weight of the band equals `(1 − r^m)/(1 + r^m)`, a pure function of
--   the local decay rate.
--
--   ```lean
--   theorem Spike.Gradient.geometric_relativeEdge(r : ℝ) (hr0 : 0 < r) (hr : r < 1) {m : ℕ} (hm : 0 < m) :
--       edgeExcess (fun i => r ^ i) m
--         / (lowerSum (fun i => r ^ i) m + upperSum (fun i => r ^ i) m)
--         = relativeEdge r m := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Probability/SpikeTruncationGradient.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Probability/SpikeTruncationGradient.lean#L98

-- Thm stub generated from Probability/SpikeTruncationGradient.lean
import Mathlib
import Definitions.hex_29.hex_38.Def_Probability_SpikeTruncationGradient

/-!
# A monotone size density manufactures an "edge" component at a truncation
boundary — and only there

Fifth component of the round-85 resolution.  After the tiny-`v` stratum is
removed by the truncation `v ≥ 2^95`, a residual left-edge weight survives in
the *pooled* kept fit.  Stratifying by bit length localises it entirely in the
band `[96, 98)` adjacent to the truncation boundary, with nothing at `≥ 98`.
This file proves that such a pattern is exactly what a *monotone size density*
produces, with no positional mechanism at all.

Model.  A band of `2m` consecutive size cells carries weights `f 0, …, f (2m-1)`.
The "edge excess" is the lower half's mass minus the upper half's.

Main results.

* `Spike.Gradient.edgeExcess_nonneg` — for any antitone (nonincreasing) size
  density the edge excess is nonnegative: a spurious left-edge weight is
  automatic.
* `Spike.Gradient.edgeExcess_eq_zero_of_flat` — a flat density gives exactly
  zero edge excess: the effect is a gradient effect, not an edge effect.
* `Spike.Gradient.geometric_relativeEdge` — for the geometric density
  `f i = r ^ i` the *relative* edge excess is exactly `(1 − r^m)/(1 + r^m)`.
* `Spike.Gradient.relativeEdge_strictAnti` — that quantity is strictly
  decreasing in `r`: the flatter the local density, the weaker the apparent
  edge component.
* `Spike.Gradient.relativeEdge_le_linear` — the quantitative decay
  `(1 − r^m)/(1 + r^m) ≤ m (1 − r)`, so at fixed band width the apparent edge
  weight is `O(1 − r)`: it vanishes as the density flattens away from the
  truncation boundary.

Together with `Catalog/Probability/SpikeStratifiedEvidence.lean` (pooled
evidence ≤ stratified evidence + null gap) this identifies the surviving
"persistence" as a truncation-boundary size gradient.
-/

open Spike.Gradient








/-! ### The geometric (Dickman-like) local density -/

theorem Spike.Gradient.geometric_relativeEdge(r : ℝ) (hr0 : 0 < r) (hr : r < 1) {m : ℕ} (hm : 0 < m) :
    edgeExcess (fun i => r ^ i) m
      / (lowerSum (fun i => r ^ i) m + upperSum (fun i => r ^ i) m)
      = relativeEdge r m := by sorry
