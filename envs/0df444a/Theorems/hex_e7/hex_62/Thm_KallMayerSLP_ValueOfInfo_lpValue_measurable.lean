-- Prove2me | Theorems.hex_e7.hex_62.Thm_KallMayerSLP_ValueOfInfo_lpValue_measurable
-- name    : KallMayerSLP.ValueOfInfo.lpValue_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:43:13.870599+00:00
-- url     : https://prove2.me/theorems/e76292a8-3bc2-4145-a42a-5c49c3dcebf8
-- title:
--   Borel measurability of the value of a linear program with continuously varying data
-- statement:
--   Let $X$ be a topological space whose open sets are measurable, and let $M:X\to\mathbb R^{\iota\times\kappa}$, $d:X\to\mathbb R^{\kappa}$, $z:X\to\mathbb R^{\iota}$ be continuous (with finite index sets $\iota,\kappa$). Then the extended-real value of the linear program
--   $$x\mapsto v(x)=\inf\{d(x)^{\mathsf T}y : M(x)y=z(x),\ y\ge 0\}\in[-\infty,+\infty]$$
--   is measurable, with the conventions $v(x)=+\infty$ for an infeasible and $v(x)=-\infty$ for an unbounded program.
--
--   Applied to $x=\xi$ and the affine data $W(\xi)$, $q(\xi)$, $h(\xi)-T(\xi)\hat x$, it shows that the recourse function $\xi\mapsto Q(\hat x;\xi)$ of a general two-stage problem with random recourse is Borel measurable, which is what makes its expectation additive in Proposition 2.2 of Kall and Mayer, Chapter 3.
--
--   **Formalization Note** The data may depend continuously on a parameter in any topological space with measurable open sets; the conclusion is measurability of the `EReal`-valued infimum, with no feasibility or boundedness assumption.
-- source:
--   Kall & Mayer, Stochastic Linear Programming (2005), Chapter 3, §2.3, p.245 (PDF 254): the expectations of the recourse function in Proposition 2.2 require measurability of the LP value in ξ

import Mathlib

open MeasureTheory Matrix

namespace KallMayerSLP.ValueOfInfo

theorem lpValue_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : X → Matrix ι κ ℝ) (d : X → κ → ℝ) (z : X → ι → ℝ)
    (hM : Continuous M) (hd : Continuous d) (hz : Continuous z) :
    Measurable (fun x => sInf ((fun y : κ → ℝ => ((d x ⬝ᵥ y : ℝ) : EReal)) ''
      {y | 0 ≤ y ∧ M x *ᵥ y = z x})) := by sorry

end KallMayerSLP.ValueOfInfo
