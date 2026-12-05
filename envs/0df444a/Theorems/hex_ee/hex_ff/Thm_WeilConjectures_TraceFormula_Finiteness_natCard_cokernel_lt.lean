-- Prove2me | Theorems.hex_ee.hex_ff.Thm_WeilConjectures_TraceFormula_Finiteness_natCard_cokernel_lt
-- name    : WeilConjectures.TraceFormula.Finiteness.natCard_cokernel_lt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:54.458715+00:00
-- url     : https://prove2.me/theorems/eeff71d4-e530-5b0c-baae-329067ba426a
-- title:
--   The cokernel of a nontrivial injection of finite groups is smaller
-- statement:
--   If $A$ is a finite abelian group and $f:B\to A$ is injective with $B$ nontrivial, then $|\operatorname{coker}f|<|A|$.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {X : Scheme.{u}} {A B : Ab.{u + 1}}

theorem WeilConjectures.TraceFormula.Finiteness.natCard_cokernel_lt [Finite (ToType A)] (f : B ⟶ A) (hf : Function.Injective f)
    (hB : Nontrivial (ToType B)) : Nat.card (ToType (cokernel f)) < Nat.card (ToType A) := by sorry
