-- Prove2me | Theorems.hex_e9.hex_f4.Thm_Turing1936_thm_10_v
-- name    : Turing1936.thm_10_v
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:50.235431+00:00
-- url     : https://prove2.me/theorems/e9f4305f-ae9d-58fe-92e0-834dda7e5912
-- title:
--   §10 theorem (v) — Dedekind's theorem for decidable sections of the computable numbers
-- statement:
--   Let $G$ be a propositional function of the computable numbers with (a) $(\exists\alpha)(\exists\beta)\{G(\alpha)\ \&\ (-G(\beta))\}$, (b) $G(\alpha)\ \&\ (-G(\beta))\to(\alpha<\beta)$, and suppose there is a general process for determining the truth value of $G(\alpha)$: a computable $\theta$ with $\theta(n)=1$ if $G(\alpha_n)$ and $\theta(n)=0$ otherwise, for every satisfactory $n$. Then there is a computable $\xi$ with $G(\alpha)\to\alpha\le\xi$ and $-G(\alpha)\to\alpha\ge\xi$ for every computable $\alpha$.
--
--   The decidability hypothesis is stated as the paper states it; it may never be satisfiable (a Rice-type argument suggests no non-trivial section of the computables is decidable from description numbers), in which case the statement holds vacuously, as in the paper.
--
--   Differences from the source:
--   - reading: 'there is a general process for determining the truth value of G(α)' → a computable θ (first definition) with θ(n) = 1 if G(αₙ) and θ(n) = 0 if not, for every satisfactory n; reason: §8 (p. 248) equates 'general process' with 'machine'; computable numbers are given to processes through description numbers (p. 254–255)
--   - encoding: propositional function of the computable numbers → G : ℝ → Prop, only its values at computable numbers are used; reason: no instance changes
--   - reading: γ(α, n): the number of 1s between the n-th and (n+1)-th 0 of α, for n an integer → gammaFn, n = 0, 1, 2, …, the '0-th 0' being the start of α; reason: the paper does not say where n starts; with this convention every φ : ℕ → ℕ arises
--   - encoding: computable number (§2): differs by an integer from the number computed by a circle-free machine → ComputableNumber x: x = z + Σ sₖ2^{-(k+1)} with z ∈ ℤ and s computed by a circle-free standard-form machine on the ℕ-indexed tape; reason: the tape convention changes no computable sequence (each tape is simulated on the other)
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, §10 theorem (v), p. 255-256

import Mathlib
import Definitions.hex_56.hex_bb.Def_Turing1936_Analysis

/-!
# Turing (1936/37): `Turing1936.thm_10_v`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- §10 theorem (v) (pp. 255–256): Dedekind's theorem for the computable numbers when there is a
general process for determining the truth value of `G(α)`. If `G` is a propositional function of
the computable numbers with (a) `(∃α)(∃β){G(α) & (−G(β))}`, (b) `G(α) & (−G(β)) → α < β`, and a
computable `θ` with `θ(n) = 1` if `G(αₙ)` and `θ(n) = 0` otherwise for every satisfactory `n`,
then there is a computable number `ξ` with `G(α) → α ≤ ξ` and `−G(α) → α ≥ ξ`. -/
theorem thm_10_v (G : ℝ → Prop)
    (ha : ∃ a b : ℝ, ComputableNumber a ∧ ComputableNumber b ∧ G a ∧ ¬ G b)
    (hb : ∀ a b : ℝ, ComputableNumber a → ComputableNumber b → G a → ¬ G b → a < b)
    (hdec : ∃ θ : ℕ → ℕ, CompFn θ ∧
      ∀ n : ℕ, Satisfactory n → ((G (alphaN n) ∧ θ n = 1) ∨ (¬ G (alphaN n) ∧ θ n = 0))) :
    ∃ ξ : ℝ, ComputableNumber ξ ∧
      ∀ a : ℝ, ComputableNumber a → (G a → a ≤ ξ) ∧ (¬ G a → ξ ≤ a) := by sorry

end Turing1936
