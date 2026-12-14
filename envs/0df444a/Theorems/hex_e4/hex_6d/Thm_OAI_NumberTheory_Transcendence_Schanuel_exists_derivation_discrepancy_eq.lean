-- Prove2me | Theorems.hex_e4.hex_6d.Thm_OAI_NumberTheory_Transcendence_Schanuel_exists_derivation_discrepancy_eq
-- name    : OAI.NumberTheory.Transcendence.Schanuel.exists_derivation_discrepancy_eq
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-14T17:08:48.135081+00:00
-- url     : https://prove2.me/theorems/e46d05fe-4c85-57ec-86fa-881a53662db3
-- title:
--   Theorem 1.5 — every additive map is the exponential discrepancy of a field derivation
-- statement:
--   OpenAI, p. 4: “**Theorem 1.5** (Differential independence). … *Equivalently, for each additive $f : \mathbb{C} \to \mathbb{C}$ there is a field derivation $\delta$ on $\mathbb{C}$ with $\delta z - \delta(e^z)/e^z = f(z)$ for every $z$.*”
--
--   The statement: for every additive map `f : ℂ →+ ℂ` there is a derivation `δ : Derivation ℚ ℂ ℂ` (a $\mathbb{Q}$-linear map $\mathbb{C} \to \mathbb{C}$ satisfying the product rule) such that `δ z - δ (Complex.exp z) / Complex.exp z = f z` for every complex $z$.
--
--   *Formalization note.* The paper calls $\delta$ a “field derivation on $\mathbb{C}$” and describes such maps on p. 4 as maps that “need only be additive and satisfy the product rule”; the Lean takes Mathlib's `Derivation ℚ ℂ ℂ`, the $\mathbb{Q}$-linear derivations. The paper states this form as equivalent to the rank form (the other milestone of this theorem), and proves the equivalence through the universal derivation into $\Omega_{\mathbb{C}/\mathbb{Q}}$ and complex linear functionals on it. This statement is the derivation form only: it does not mention the rank form or the equivalence, which the paper presents with “Equivalently”.
-- source:
--   OpenAI, Schanuel's conjecture, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/paper.pdf, p. 4, Theorem 1.5 (derivation form); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/SchanuelDiscrepancies.lean (result family 382), Apache License 2.0

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.Derivation.Basic

namespace OAI.NumberTheory.Transcendence.Schanuel

theorem exists_derivation_discrepancy_eq (f : ℂ →+ ℂ) :
    ∃ δ : Derivation ℚ ℂ ℂ, ∀ z : ℂ, δ z - δ (Complex.exp z) / Complex.exp z = f z := by
  sorry

end OAI.NumberTheory.Transcendence.Schanuel
