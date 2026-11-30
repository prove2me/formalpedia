-- Prove2me | Theorems.hex_aa.hex_e7.Thm_AugConfig29_geomFrac_ge_ratio
-- name    : AugConfig29.geomFrac_ge_ratio
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T01:04:25.955312+00:00
-- url     : https://prove2.me/theorems/aae74362-aa74-448c-b932-d11634b6ad09
-- title:
--   The independence-ratio lower bound `|V| / α(G) ≤ geomFrac G`.
-- statement:
--   The independence-ratio lower bound `|V| / α(G) ≤ geomFrac G`.
--
--   ```lean
--   theorem AugConfig29.geomFrac_ge_ratio(G : SimpleGraph V) (hα : 0 < G.indepNum) :
--       (Fintype.card V : ℝ) / (G.indepNum : ℝ) ≤ geomFrac G := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Geometry/AugmentedConfig29.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Geometry/AugmentedConfig29.lean#L165

-- Thm stub generated from Geometry/AugmentedConfig29.lean
import Mathlib
import Definitions.hex_35.hex_71.Def_Geometry_AugmentedConfig29
/-
Copyright (c) 2026 Harmonic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# The 29-vertex augmented configuration: geometric fractional chromatic number > 4

**Research mission (v19d, team mode): "Geometric fractional chromatic number of the
29-vertex augmented configuration exceeds 4."**

The headline object of Matolcsi–Ruzsa–Varga–Zsámboki (`MRVZ`) is the 27-vertex
unit-distance configuration `G_27`, augmented by two further vertices to a
29-vertex configuration `G_29`.  The paper's core technical result is that `G_29`
has *geometric fractional chromatic number* strictly greater than `4`, and this is
what pushes the fractional chromatic number of the plane above `4` (de Grey,
`deGrey`; Erdős independence-ratio framing, `Er87`).

The whole reduction rests on a single, purely combinatorial mechanism:

* the geometric fractional chromatic number `geomFrac G` is bounded below by the
  *inverse independence ratio* `|V| / α(G)`;
* consequently `4 · α(G) < |V|` forces `geomFrac G > 4`.

For `G_29` the certificate is exactly `α(G_29) = 7`, since `4 · 7 = 28 < 29`.

## What this file proves (honestly)

Formalising the *literal* Euclidean coordinates and the exact unit-distance edge
set of `G_29` and computing its independence number geometrically is out of reach
here.  Instead we make the *combinatorial certificate* fully rigorous:

* We build the LP-duality engine (`FracColoring`, `geomFrac`,
  `geomFrac_gt_four_of_indep_ratio`) from first principles.
* We exhibit an explicit **29-vertex combinatorial model** `G29` — a disjoint
  union of seven cliques covering the `29` vertices — whose independence number is
  **exactly `7`**, i.e. it has the same independence-ratio certificate `7/29 < 1/4`
  as the geometric `G_29`.
* We deduce `geomFrac G29 > 4`, the exact conclusion of the `MRVZ` mechanism at
  `n = 29`.

The model is *not* the literal unit-distance graph of `MRVZ`; it is the smallest
faithful witness that the independence-ratio engine genuinely reaches the strict
regime `> 4` at `29` vertices with independence number `7`.

## References

* Matolcsi, Ruzsa, Varga, Zsámboki, on the fractional chromatic number of the plane.
* A. D. N. J. de Grey, "The chromatic number of the plane is at least 5" (2018).
* P. Erdős, independence-ratio problems for unit-distance graphs.
-/

open SimpleGraph Finset
open scoped BigOperators

open AugConfig29

/-! ## The LP-duality engine (independence-ratio lower bound)

Self-contained reconstruction of the covering-LP lower bound driving the `MRVZ`
programme. -/

variable {V : Type*} [Fintype V] [DecidableEq V]


open FracColoring

variable {G : SimpleGraph V}

theorem AugConfig29.geomFrac_ge_ratio(G : SimpleGraph V) (hα : 0 < G.indepNum) :
    (Fintype.card V : ℝ) / (G.indepNum : ℝ) ≤ geomFrac G := by sorry
