-- Prove2me | Theorems.hex_ed.hex_c9.Thm_WeilConjectures_CurveTrace_Nonreduced_curve_topologicalKrullDim_le_one
-- name    : WeilConjectures.CurveTrace.Nonreduced.curve_topologicalKrullDim_le_one
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:47.125704+00:00
-- url     : https://prove2.me/theorems/edc9c383-ae76-57f6-8341-bceb1cbcc8b6
-- title:
--   A scheme of relative dimension one over a field has dimension at most one
-- statement:
--   If $f:X\to\operatorname{Spec}k$ has relative dimension $1$, then the topological Krull dimension of $X$ is at most $1$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Definition 29.30.1 (tag 02NJ), p. 54. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f3.hex_9b.Def_AlgebraicGeometry_Scheme_Hom_EventualRelativeDimension

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Topology Order

theorem WeilConjectures.CurveTrace.Nonreduced.curve_topologicalKrullDim_le_one {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (hf : f.HasRelativeDimension 1) :
    topologicalKrullDim X ≤ 1 := by sorry
