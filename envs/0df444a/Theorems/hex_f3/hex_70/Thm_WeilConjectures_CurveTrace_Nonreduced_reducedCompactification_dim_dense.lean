-- Prove2me | Theorems.hex_f3.hex_70.Thm_WeilConjectures_CurveTrace_Nonreduced_reducedCompactification_dim_dense
-- name    : WeilConjectures.CurveTrace.Nonreduced.reducedCompactification_dim_dense
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:46.595706+00:00
-- url     : https://prove2.me/theorems/f3708413-3862-57bd-88e1-abd37b887736
-- title:
--   The reduced compactification of a curve has dimension at most one and contains it densely
-- statement:
--   Let $j:X\to P$ be an open immersion of dense image and $p:P\to\operatorname{Spec}k$ proper with $pj$ of relative dimension $1$. Then $\dim P_{\mathrm{red}}\le1$ and the reduced open immersion $X_{\mathrm{red}}\to P_{\mathrm{red}}$ has dense image.
-- source:
--   Stacks Project, chapter Topology (chapter PDF compiled 2026-07-14), Lemma 5.10.2 (tag 0B7I), p. 16; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Definition 29.30.1 (tag 02NJ), p. 54. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f3.hex_9b.Def_AlgebraicGeometry_Scheme_Hom_EventualRelativeDimension
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Topology Order

theorem WeilConjectures.CurveTrace.Nonreduced.reducedCompactification_dim_dense {k : Type} [Field k]
    {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of k)) [IsProper p] (hdense : DenseRange j)
    (hCurve : (j ≫ p).HasRelativeDimension 1) :
    topologicalKrullDim (reduction P) ≤ 1 ∧ DenseRange (reducedOpenMap j) := by sorry
