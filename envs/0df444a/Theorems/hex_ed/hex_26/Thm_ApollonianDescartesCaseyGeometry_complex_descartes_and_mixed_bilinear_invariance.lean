-- Prove2me | Theorems.hex_ed.hex_26.Thm_ApollonianDescartesCaseyGeometry_complex_descartes_and_mixed_bilinear_invariance
-- name    : ApollonianDescartesCaseyGeometry.complex_descartes_and_mixed_bilinear_invariance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:09:40.578331+00:00
-- url     : https://prove2.me/theorems/ed26f491-398e-58b0-9692-206d0b3c7aca
-- title:
--   Complex descartes and mixed bilinear invariance: **Theorem 2** (`complex_descartes_and_mixed_bilinear_invariance`):
-- statement:
--   **Theorem 2** (`complex_descartes_and_mixed_bilinear_invariance`):
--       Lagarias-Mallows-Wilks (2002) Complex Descartes Theorem and mixed bilinear invariance:
--       for complex curvature-centers `w_k = u_k + i*v_k`, simultaneous Vieta reflection
--       `(b₄', u₄', v₄') = (2*(b₁+b₂+b₃)-b₄, 2*(u₁+u₂+u₃)-u₄, 2*(v₁+v₂+v₃)-v₄)` preserves
--       identically both real and imaginary parts of `2*∑ w_k^2 - (∑ w_k)^2` and both real and
--       imaginary parts of the mixed Lorentz bilinear form `2*∑ b_k*w_k - (∑ b_k)*(∑ w_k)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.complex_descartes_and_mixed_bilinear_invariance` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L130-L153

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.complex_descartes_and_mixed_bilinear_invariance
    (b1 b2 b3 b4 u1 u2 u3 u4 v1 v2 v3 v4 : Int) :
    let b4' := 2 * (b1 + b2 + b3) - b4;
    let u4' := 2 * (u1 + u2 + u3) - u4;
    let v4' := 2 * (v1 + v2 + v3) - v4;
    let cRe := fun x1 x2 x3 x4 y1 y2 y3 y4 : Int =>
      2 * ((x1 ^ 2 - y1 ^ 2) + (x2 ^ 2 - y2 ^ 2) + (x3 ^ 2 - y3 ^ 2) + (x4 ^ 2 - y4 ^ 2))
      - ((x1 + x2 + x3 + x4) ^ 2 - (y1 + y2 + y3 + y4) ^ 2);
    let cIm := fun x1 x2 x3 x4 y1 y2 y3 y4 : Int =>
      4 * (x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4) - 2 * (x1 + x2 + x3 + x4) * (y1 + y2 + y3 + y4);
    let mBil := fun p1 p2 p3 p4 q1 q2 q3 q4 : Int =>
      2 * (p1 * q1 + p2 * q2 + p3 * q3 + p4 * q4) - (p1 + p2 + p3 + p4) * (q1 + q2 + q3 + q4);
    cRe u1 u2 u3 u4' v1 v2 v3 v4' = cRe u1 u2 u3 u4 v1 v2 v3 v4 ∧
    cIm u1 u2 u3 u4' v1 v2 v3 v4' = cIm u1 u2 u3 u4 v1 v2 v3 v4 ∧
    mBil b1 b2 b3 b4' u1 u2 u3 u4' = mBil b1 b2 b3 b4 u1 u2 u3 u4 ∧
    mBil b1 b2 b3 b4' v1 v2 v3 v4' = mBil b1 b2 b3 b4 v1 v2 v3 v4 := by sorry
