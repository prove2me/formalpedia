-- Prove2me | Theorems.hex_f1.hex_ce.Thm_WeilConjectures_CurveTrace_Balanced_rightRegular_weighted_trace
-- name    : WeilConjectures.CurveTrace.Balanced.rightRegular_weighted_trace
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:50:08.824482+00:00
-- url     : https://prove2.me/theorems/f1ceaf0b-d05d-588c-8881-44a9b62605fe
-- title:
--   For a finite projective right module over an algebra $A$ finite projective over a commutative ring $k$, the $k$-trace of an endomorphism weighted by $a\in A$ is a weighted character of its $A$-trace
-- statement:
--   Let $k$ be a commutative ring, $A$ a $k$-algebra (not necessarily commutative) that is finite and projective as a $k$-module, and $M$ a module over the opposite ring $A^{\mathrm{op}}$, with a compatible $k$-module structure (`IsScalarTower k Aᵐᵒᵖ M`), that is finite and projective over $A^{\mathrm{op}}$. Let $f\colon M\to M$ be an $A^{\mathrm{op}}$-linear map and $a\in A$. Then $M$ is finite and projective over $k$ (`rightRegular_moduleFinite`, `rightRegular_moduleProjective`), and `rightWeightedOperator k A M f a` is the $k$-linear endomorphism of $M$ given by $f$ followed by the action of $a$.
--
--   Then the image under `CurveTrace.traceQuotAddEquiv` of the Hattori–Stallings trace over $k$ (`CurveTrace.hsTrace`) of `rightWeightedOperator k A M f a` equals the value of the additive map `weightedCoefficientCharacter k A A (LinearMap.mulRight A a)` on the Hattori–Stallings trace of $f$ over $A^{\mathrm{op}}$.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_87.hex_b2.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameRegularTrace
import Definitions.hex_73.hex_81.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameRightUnit
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Definitions.hex_e5.hex_0b.Def_WeilConjectures_CurveTrace_PerfectWeightedCharacter
set_option autoImplicit false

set_option autoImplicit false
open WeilConjectures.CurveTrace.Balanced
variable (k A M : Type*) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M]
  [Module.Finite k A] [Module.Projective k A]

theorem WeilConjectures.CurveTrace.Balanced.rightRegular_weighted_trace (f : M →ₗ[Aᵐᵒᵖ] M) (a : A) :
    letI : Module.Finite k M := WeilConjectures.CurveTrace.Balanced.rightRegular_moduleFinite k A M
    letI : Module.Projective k M := WeilConjectures.CurveTrace.Balanced.rightRegular_moduleProjective k A M
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.Balanced.rightWeightedOperator k A M f a)) =
      WeilConjectures.CurveTrace.Balanced.weightedCoefficientCharacter k A A (LinearMap.mulRight A a) (WeilConjectures.CurveTrace.hsTrace f) := by sorry
