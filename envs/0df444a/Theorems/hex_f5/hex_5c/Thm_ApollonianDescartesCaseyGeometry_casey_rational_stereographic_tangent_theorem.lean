-- Prove2me | Theorems.hex_f5.hex_5c.Thm_ApollonianDescartesCaseyGeometry_casey_rational_stereographic_tangent_theorem
-- name    : ApollonianDescartesCaseyGeometry.casey_rational_stereographic_tangent_theorem
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:11:00.198185+00:00
-- url     : https://prove2.me/theorems/f55c3a1a-a880-55c5-a27a-5ba49ced68cb
-- title:
--   Casey rational stereographic tangent theorem: **Theorem 15** (`casey_rational_stereographic_tangent_theorem`):
-- statement:
--   **Theorem 15** (`casey_rational_stereographic_tangent_theorem`):
--       Exact rational-stereographic proof of Casey's (1866) Generalized Ptolemy Theorem:
--       for circles of radii `r_k` internally tangent to a circle `(0, 0; R)` at stereographic points
--       `R*(1 - s_k^2, 2*s_k)/(1 + s_k^2)`,
--       (i) the cleared squared external tangent length factors completely by vertex as
--           `4*(1 + s₁^2)*(1 + s₂^2)*(R - r₁)*(R - r₂)*(s₁ - s₂)^2`;
--       (ii) Euler's 1D identity `(s₂ - s₁)*(s₄ - s₃) + (s₄ - s₁)*(s₃ - s₂) = (s₃ - s₁)*(s₄ - s₂)`
--            immediately certifies Casey's equation `t₁₂*t₃₄ + t₁₄*t₂₃ = t₁₃*t₂₄` along `s₁ ≤ s₂ ≤ s₃ ≤ s₄`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.casey_rational_stereographic_tangent_theorem` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L581-L600

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.casey_rational_stereographic_tangent_theorem (R r1 r2 s1 s2 s3 s4 : Int) :
    let d1 := 1 + s1 ^ 2;
    let d2 := 1 + s2 ^ 2;
    let cx1 := (R - r1) * (1 - s1 ^ 2);
    let cy1 := (R - r1) * (2 * s1);
    let cx2 := (R - r2) * (1 - s2 ^ 2);
    let cy2 := (R - r2) * (2 * s2);
    (d2 * cx1 - d1 * cx2) ^ 2 + (d2 * cy1 - d1 * cy2) ^ 2 - d1 ^ 2 * d2 ^ 2 * (r1 - r2) ^ 2
      = 4 * d1 * d2 * (R - r1) * (R - r2) * (s1 - s2) ^ 2 ∧
    (s2 - s1) * (s4 - s3) + (s4 - s1) * (s3 - s2) = (s3 - s1) * (s4 - s2) := by sorry
