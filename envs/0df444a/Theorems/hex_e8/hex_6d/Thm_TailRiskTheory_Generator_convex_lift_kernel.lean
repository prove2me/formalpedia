-- Prove2me | Theorems.hex_e8.hex_6d.Thm_TailRiskTheory_Generator_convex_lift_kernel
-- name    : TailRiskTheory.Generator.convex_lift_kernel
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-12T01:43:27.665671+00:00
-- url     : https://prove2.me/theorems/e86d8b85-281c-55ba-ac6c-f6babc375d61
-- title:
--   Variable-level convexity transfer kernel: tail-lift mixture inequality for p-tail pairs (theorem 1(ii) reduction child)
-- statement:
--   **Variable-level convexity transfer kernel — child of Theorem 1(ii), p. 9.** Same setting as the subadditivity kernel: atomless probability space, $p\in(0,1)$, $\rho$ convex on $L^\infty(P)$ [(A3), p. 18], and `IsPTailOf P p L X` meaning $L$ realizes the $p$-tail law of $X$ [Eq. (2), p. 6]. **Claim:** for all $X,Y\in L^\infty(P)$ and all $\lambda\in[0,1]$ there exist tail-lifts $L_X\rightsquigarrow X$, $L_Y\rightsquigarrow Y$ and $L_C\rightsquigarrow \lambda X+(1-\lambda)Y$ with the mixture inequality $\rho(L_C)\le \lambda\,\rho(L_X)+(1-\lambda)\,\rho(L_Y)$. Together with the pair axiom this transfers convexity from $\rho$ to its generator $\rho^*$ (second conjunct of Theorem 1(ii)). **Evidence basis.** Six $\lambda$-deformed convexity instances were constructed EXACTLY (cellwise mixtures with exact laws and tail-images, $\lambda\in\{1/2,1/3,2/3\}$, on the T1 geometry and the $(\alpha_0,\beta_2)$ star-Q witness), each yielding the consequence $f(T(M))\le \lambda f(\alpha_X)+(1-\lambda)f(\alpha_Y)$ for convex-pullback $f$; these are the certified feedstock for the general statement, and an exact-rational LP/Farkas regeneration recipe (wrapped rows at cell granularity $G\ge 1/16$, mixture-triple hypothesis rows) is documented but not yet run. The general universal statement is OPEN.
-- source:
--   "A Theory for Measures of Tail Risk", Theorem 1(ii), p. 9 — Prove2Me mission TailRiskTheory.Generator, theorem_1_ii (id 73f3bcba-87c4-42b9-98a1-1ad9cbcbd73d); variable-level transfer-kernel decomposition per the platform Reductions workflow

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

namespace TailRiskTheory.Generator

theorem convex_lift_kernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho : (Ω → ℝ) → ℝ) (hconv : IsConvexRM P rho)
    (X Y : Ω → ℝ) (hX : X ∈ Linf P) (hY : Y ∈ Linf P) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    ∃ (LX LY LC : Ω → ℝ), LX ∈ Linf P ∧ LY ∈ Linf P ∧ LC ∈ Linf P ∧
      IsPTailOf P p LX X ∧ IsPTailOf P p LY Y ∧
      IsPTailOf P p LC (fun ω => lam * X ω + (1 - lam) * Y ω) ∧
      rho LC ≤ lam * rho LX + (1 - lam) * rho LY := by sorry

end TailRiskTheory.Generator
