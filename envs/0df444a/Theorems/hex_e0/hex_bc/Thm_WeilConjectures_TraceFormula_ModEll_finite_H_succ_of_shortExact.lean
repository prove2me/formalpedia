-- Prove2me | Theorems.hex_e0.hex_bc.Thm_WeilConjectures_TraceFormula_ModEll_finite_H_succ_of_shortExact
-- name    : WeilConjectures.TraceFormula.ModEll.finite_H_succ_of_shortExact
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T13:44:14.000766+00:00
-- url     : https://prove2.me/theorems/e0bc18ef-fe39-5691-9f8d-2ac3fdc72fc1
-- title:
--   Finiteness of étale cohomology passes to the subsheaf one degree up
-- statement:
--   Let $X$ be a scheme and $0\to F\to G\to C\to 0$ a short exact sequence of abelian sheaves on the small étale site of $X$. If $H^q(X,C)$ and $H^{q+1}(X,G)$ are finite, then $H^{q+1}(X,F)$ is finite.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XIV, 1.7 (long exact cohomology sequence). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_03.hex_b2.Def_WeilConjectures_Etale_LongExact
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_89.hex_a8.Def_WeilConjectures_TraceFormula_CorollaryModEllFinGood

set_option autoImplicit false
open WeilConjectures.TraceFormula.ModEll
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale

theorem WeilConjectures.TraceFormula.ModEll.finite_H_succ_of_shortExact {X : Scheme.{0}} {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact) (q : ℕ) (h₃ : Finite (S.X₃.H q)) (h₂ : Finite (S.X₂.H (q + 1))) :
    Finite (S.X₁.H (q + 1)) := by sorry
