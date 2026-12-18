-- Prove2me | Theorems.hex_fb.hex_fb.Thm_StochOptCoupling_proposition_6
-- name    : StochOptCoupling.proposition_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:37.249585+00:00
-- url     : https://prove2.me/theorems/fbfb039d-0b4d-52a9-8234-382029d54d33
-- title:
--   Proposition 6 — stochastic-orbit ambiguity menus: a non-EU representation exists iff C is not min-closed; a non-EU preference exists if C is strongly non-min-closed
-- statement:
--   Let the outcome space be a compact set $X=K\subseteq\mathbb R^n$, and let $C$ satisfy the standing assumptions of Section 2. Consider the stochastic-orbit menus $A_C(\mu)=\{\nu:\nu\preceq_C\mu\}$. Each continuous $u$ and $\alpha\in[0,1]$ define the representation $\tilde V(\mu)=\alpha\max_{A_C(\mu)}\int u+(1-\alpha)\min_{A_C(\mu)}\int u$ and the preference $\mu_1\tilde\precsim\mu_2\iff\tilde V(\mu_1)\le\tilde V(\mu_2)$.
--
--   (i) Some such $\tilde V$ is not an expected utility representation if and only if $C$ is not min-closed.
--   (ii) If $C$ is strongly non-min-closed, then some such preference $\tilde\precsim$ is not an expected utility preference.
--
--   Differences from the source:
--   - reading: C "contains −1, 1 and can be approximated by continuous functions from above" → C satisfies all standing assumptions (i)-(iv) of Section 2; reason: the proof applies Theorem 1, which needs them
--   - reading: "for some function u" → u continuous; reason: the proof applies Theorem 1 to u and to −u, which needs both upper semicontinuous
--   - reading: expected utility representation; expected utility preference → Ṽ(µ) = ∫ û dµ for a bounded Borel û; a bounded Borel û with Ṽ(µ₁) ≤ Ṽ(µ₂) ⇔ ∫ û dµ₁ ≤ ∫ û dµ₂; reason: vNM utilities on all of Δ(X) must be integrable against every lottery, i.e. bounded Borel; the argument of A.9 (pp. 98-100) uses only ∫ û dη for η ≪ µ₀ with bounded density, so it covers this class
--   - reading: two distinct solutions "not affinely related"; µ₀ with density bounded away from zero → neither g_i equals a·g_j + b µ₀-a.e.; µ₀ = ρ·Lebesgue on X with ρ ≥ c > 0; reason: the proof concludes from µ₀-a.e. affine relations
--   - encoding: X a compact set in ℝⁿ; Lebesgue measure on X → the subtype K of EuclideanSpace ℝ (Fin n) with [CompactSpace K]; lebOn K; reason: same space and measure
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Proposition 6, p. 46 (PDF 46)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_a6.hex_4d.Def_StochOptCoupling_AmbiguityMenus

open MeasureTheory

namespace StochOptCoupling

/-- **Proposition 6** (arXiv:2603.11448v1, Proposition 6, p. 46). Let the outcomes form a compact set
`X = K ⊆ ℝⁿ`, and let `C` satisfy the standing assumptions of Section 2. Consider the stochastic-orbit
ambiguity menus `A_C(μ) = {ν : ν ⪯_C μ}` and the induced representations
`Ṽ(μ) = α max_{A_C(μ)} ∫ u + (1 - α) min_{A_C(μ)} ∫ u` (`u` continuous, `α ∈ [0,1]`).
(i) Some `Ṽ` is not an expected utility representation iff `C` is not min-closed.
(ii) If `C` is strongly non-min-closed, some induced preference `≾̃` is not an expected utility
preference. -/
theorem proposition_6 {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) [CompactSpace K]
    (C : Set (K → ℝ)) (hC : IsTestCone C) :
    ((∃ u : C(K, ℝ), ∃ α ∈ Set.Icc (0 : ℝ) 1, ¬ IsEURepresentation (orbitMenuValue C u α)) ↔
        ¬ MinClosed C) ∧
    (StronglyNonMinClosed K C →
      ∃ u : C(K, ℝ), ∃ α ∈ Set.Icc (0 : ℝ) 1, ¬ IsEUPreference (orbitMenuValue C u α)) := by sorry

end StochOptCoupling
