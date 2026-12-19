-- Prove2me | Theorems.hex_e3.hex_98.Thm_DelegUnique_condition_4_1_sufficiency_measurable
-- name    : DelegUnique.condition_4_1_sufficiency_measurable
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:41.43207+00:00
-- url     : https://prove2.me/theorems/e39826d2-e0a4-5972-a8e9-1531a6d15bbb
-- title:
--   Section 4, pp. 19–20 — condition (4.1) gives a strict Nash equilibrium that is the unique CCE in games with bounded measurable utilities
-- statement:
--   Let each action set be a measurable space and each utility bounded and measurable. If for some profile $a^*$ and weights $\gamma_i > 0$ the local potential satisfies $\Phi(a) < 0$ for every $a \ne a^*$, then $a^*$ is a strict Nash equilibrium and $\delta_{a^*}$ is the unique CCE among probability measures on the product $\sigma$-algebra.
--
--   Differences from the source:
--   - encoding: distributions on A in the continuum setting → probability measures on the product σ-algebra, with an integrability clause that is automatic for bounded measurable utilities; reason: the convention of pp. 9 and 20
--   - encoding: 'uniqueness of CCE' → measCCE u = {Measure.dirac a*}; reason: 'unique' means a singleton set
--   - generalization: the standing assumption |A_i| ≥ 2 (p. 7) → no lower bound on the size of the action sets; reason: the assumption only avoids trivialities; the Lean statement specializes to the source's case |A_i| ≥ 2
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Section 4, pp. 19–20

import Mathlib
import Definitions.hex_6b.hex_d1.Def_DelegUnique_measCCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame
open MeasureTheory

namespace DelegUnique

/-- **Condition (4.1) suffices for games with bounded measurable utilities** (arXiv:2602.21470v1,
Section 4, pp. 19–20). If the action sets are measurable spaces, utilities are bounded and
measurable, and `Φ(a) < 0` for all `a ≠ a*` for some weights `γ_i > 0`, then `a*` is a strict Nash
equilibrium and `δ_{a*}` is the unique CCE. -/
theorem condition_4_1_sufficiency_measurable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, MeasurableSpace (A i)] (u : ι → (∀ i, A i) → ℝ)
    (hu : IsBoundedMeasurableGame u) (aStar : ∀ i, A i) (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i)
    (hΦ : ∀ a, a ≠ aStar → localPotential u γ aStar a < 0) :
    IsStrictNE u aStar ∧ measCCE u = {Measure.dirac aStar} := by sorry

end DelegUnique
