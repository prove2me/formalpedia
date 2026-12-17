-- Prove2me | Theorems.hex_e3.hex_e6.Thm_TargetingNoTransfers_corollary_3
-- name    : TargetingNoTransfers.corollary_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:01:59.878985+00:00
-- url     : https://prove2.me/theorems/e3e658f7-5eac-5d87-a018-6916641e64dc
-- title:
--   Corollary 3 — IC indirect utilities are Lipschitz and x_U is their a.e.-unique bounded nonnegative implementation
-- statement:
--   Let $N\ge2$ and let $U(\theta)=\theta\cdot x(\theta)$ on $\Gamma$ for an allocation rule $x$ satisfying (IC'). Then
--   1. $U$ is Lipschitz on $\Gamma$;
--   2. at every $\theta\in\Gamma^\circ$ where $\nabla_HU(\theta)$ exists, $x_U(\theta)=\nabla_HU(\theta)-\mathbf 1(\nabla_HU(\theta)\cdot\theta-U(\theta))\in\mathbb R^N_+$;
--   3. $x_U$ is uniformly bounded on the points of $\Gamma^\circ$ where it is defined;
--   4. for $m$-a.e. $\theta\in\Gamma$, $\nabla_HU(\theta)$ exists and $U(\theta)=\theta\cdot x_U(\theta)$;
--   5. every allocation rule satisfying (IC') and implementing $U$ coincides with $x_U$ $m$-a.e. on $\Gamma$.
--
--   Differences from the source:
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
--   - reading: U(θ) = θ · x_U(θ) almost everywhere, with x_U defined where ∇_H U(θ) exists; 'a.e.' unqualified → for m-a.e. θ ∈ Γ, ∇_H U(θ) exists and U(θ) = θ · x_U(θ); both a.e. clauses use m (Lebesgue measure on Γ); reason: x_U is only defined where the intrinsic gradient exists, which is m-a.e. by Rademacher (the proof's argument)
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Corollary 3, p. 33

import Mathlib
import Definitions.hex_16.hex_81.Def_TargetingNoTransfers_UtilitySpace

open MeasureTheory

namespace TargetingNoTransfers

/-- **Corollary 3** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Corollary 3, p. 33). Every indirect utility `U` implemented by an
allocation rule satisfying (IC') is Lipschitz continuous. At every `θ ∈ Γ°` where `∇_H U(θ)`
exists, `x_U(θ) = ∇_H U(θ) − 𝟙(∇_H U(θ)·θ − U(θ))` lies in `ℝ^N_+`; `x_U` is uniformly bounded,
and `U(θ) = θ · x_U(θ)` almost everywhere. Every allocation rule satisfying (IC') and implementing
`U` coincides with `x_U` a.e.

**Formalization Note.**
* "Almost everywhere" is with respect to `m` (`(N−1)`-dimensional Lebesgue measure) on `Γ`.
  `x_U` is defined only where `∇_H U` exists, so "`U = θ · x_U` a.e." is read as "for a.e. `θ`,
  `∇_H U(θ)` exists and `U(θ) = θ · x_U(θ)`" (Rademacher).
* Uniform boundedness: one bound `M` for `‖x_U(θ)‖` at all `θ ∈ Γ°` where `∇_H U(θ)` exists.
-/
theorem corollary_3 {N : ℕ} (hN : 2 ≤ N) (U : Pt N → ℝ) (x : Pt N → Pt N)
    (hx : IsAllocation x) (hIC : IsIC x) (hU : ∀ θ ∈ simplex N, U θ = dot θ (x θ)) :
    (∃ K : NNReal, LipschitzOnWith K U (simplex N)) ∧
    (∀ θ ∈ relInterior N, (∃ w, IsIntrinsicGrad U θ w) → ∀ i, 0 ≤ xU U θ i) ∧
    (∃ M : ℝ, ∀ θ ∈ relInterior N, (∃ w, IsIntrinsicGrad U θ w) → ‖xU U θ‖ ≤ M) ∧
    (∀ᵐ θ ∂((volH N).restrict (simplex N)),
      (∃ w, IsIntrinsicGrad U θ w) ∧ U θ = dot θ (xU U θ)) ∧
    (∀ x' : Pt N → Pt N, IsAllocation x' → IsIC x' → (∀ θ ∈ simplex N, U θ = dot θ (x' θ)) →
      x' =ᵐ[(volH N).restrict (simplex N)] xU U) := by sorry

end TargetingNoTransfers
