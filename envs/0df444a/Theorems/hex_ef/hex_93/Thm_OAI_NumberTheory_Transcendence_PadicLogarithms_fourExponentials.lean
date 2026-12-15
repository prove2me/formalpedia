-- Prove2me | Theorems.hex_ef.hex_93.Thm_OAI_NumberTheory_Transcendence_PadicLogarithms_fourExponentials
-- name    : OAI.NumberTheory.Transcendence.PadicLogarithms.fourExponentials
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T17:38:50.800898+00:00
-- url     : https://prove2.me/theorems/ef9399cb-ed85-51c8-a283-73115f97b445
-- title:
--   Corollary 1.3 — p-adic four exponentials
-- statement:
--   OpenAI, p. 4: “**Corollary 1.3** ($p$-adic four exponentials). *Let $p$ be a prime and let $x_1, x_2, y_1, y_2 \in \mathbf{C}_p$. Suppose that $x_1, x_2$ are linearly independent over $\mathbf{Q}$ and that $y_1, y_2$ are linearly independent over $\mathbf{Q}$. Assume also that $|x_i y_j|_p < p^{-1/(p-1)}$ for all $i, j$, where $|p|_p = p^{-1}$. At least one of the four values $\exp_p(x_i y_j)$ of the $p$-adic exponential is transcendental over $\mathbf{Q}$.*”
--
--   The statement: for every prime $p$ and every pair of families `x y : Fin 2 → ℂ_[p]`, each linearly independent over $\mathbb{Q}$, such that `‖x i * y j‖ < expRadius p` for all `i j` (the bundle's $p^{-1/(p-1)}$), there are `i j` such that `NormedSpace.exp (x i * y j)`, Mathlib's exponential on `ℂ_[p]`, is transcendental over $\mathbb{Q}$.
--
--   *Formalization note.* The paper's $\exp_p$ is Mathlib's `NormedSpace.exp` on `ℂ_[p]`, the sum of the exponential series; the hypothesis on the norms of the products $x_i y_j$ is the one printed.
-- source:
--   OpenAI, The conjectures of Leopoldt and Gross–Kuz’min, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf, p. 4, Corollary 1.3; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/PadicLogarithms.lean (result family 382), Apache License 2.0

import Definitions.hex_d8.hex_57.Def_PadicLogarithms
import Mathlib.Analysis.Normed.Algebra.Exponential

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open PadicComplex MvPolynomial

attribute [local instance 2000] Valued.completable

theorem fourExponentials :
  ∀ (p : ℕ) [Fact p.Prime] (x y : Fin 2 → ℂ_[p]),
    LinearIndependent ℚ x → LinearIndependent ℚ y →
    (∀ i j, ‖x i * y j‖ < expRadius p) →
    ∃ i j, Transcendental ℚ (NormedSpace.exp (x i * y j)) := by
  sorry

end OAI.NumberTheory.Transcendence.PadicLogarithms
