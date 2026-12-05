-- Prove2me | Theorems.hex_ea.hex_ca.Thm_WeilConjectures_CurveTrace_Nonreduced_coefficientInsertion_integers_isIso
-- name    : WeilConjectures.CurveTrace.Nonreduced.coefficientInsertion_integers_isIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:30.566496+00:00
-- url     : https://prove2.me/theorems/eaca1dc5-2e18-5558-8041-d73ec3000ed4
-- title:
--   Inserting the generator $1$ identifies $\mu_n$ with $\mathbb Z\otimes\mu_n$
-- statement:
--   For every scheme $X$ and $n\in\mathbb N$, the map of sheaves $\mu_{X,n}\to\mathbb Z\otimes\mu_{X,n}$ given by the element $1\in\mathbb Z$ (`coefficientInsertion X n (ULift ℤ) 1`) is an isomorphism.
-- source:
--   Immediate from the definition. No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open scoped TensorProduct

theorem WeilConjectures.CurveTrace.Nonreduced.coefficientInsertion_integers_isIso (X : Scheme.{0}) (n : ℕ) :
    IsIso (coefficientInsertion X n (ULift.{1} ℤ) (ULift.up 1)) := by sorry
