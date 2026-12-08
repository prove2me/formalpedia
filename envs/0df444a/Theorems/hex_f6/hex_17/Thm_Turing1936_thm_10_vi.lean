-- Prove2me | Theorems.hex_f6.hex_17.Thm_Turing1936_thm_10_vi
-- name    : Turing1936.thm_10_vi
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:58.543199+00:00
-- url     : https://prove2.me/theorems/f617976e-ff7a-5d56-9ce5-ad1e1d7d1247
-- title:
--   §10 theorem (vi) — computable intermediate value theorem for increasing continuous computable functions
-- statement:
--   If $\alpha$ and $\beta$ are computable, $\alpha<\beta$ and $\varphi(\alpha)<0<\varphi(\beta)$, where $\varphi$ is a computable increasing continuous function (of a computable variable), then there is a unique computable number $\gamma$ with $\alpha<\gamma<\beta$ and $\varphi(\gamma)=0$.
--
--   Differences from the source:
--   - reading: computable function of a computable variable (§10, p. 255) → IsCompFnCV f: a computable φ (first definition) with satisfactory values at satisfactory arguments and f(αₙ) = α_{φ(n)} for every satisfactory n; reason: the paper's definition, with αₙ = tan(π(βₙ − ½)) (0 if βₙ ∈ {0,1}); values of f off the computable numbers are irrelevant
--   - reading: 'increasing' → strictly increasing on the computable numbers; reason: the asserted uniqueness fails for a non-strictly increasing φ with a flat zero set
--   - reading: 'continuous' → ε–δ continuity at every computable point, among computable points; reason: φ is only defined on the computable numbers
--   - reading: γ(α, n): the number of 1s between the n-th and (n+1)-th 0 of α, for n an integer → gammaFn, n = 0, 1, 2, …, the '0-th 0' being the start of α; reason: the paper does not say where n starts; with this convention every φ : ℕ → ℕ arises
--   - encoding: computable number (§2): differs by an integer from the number computed by a circle-free machine → ComputableNumber x: x = z + Σ sₖ2^{-(k+1)} with z ∈ ℤ and s computed by a circle-free standard-form machine on the ℕ-indexed tape; reason: the tape convention changes no computable sequence (each tape is simulated on the other)
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, §10 theorem (vi), p. 256

import Mathlib
import Definitions.hex_56.hex_bb.Def_Turing1936_Analysis

/-!
# Turing (1936/37): `Turing1936.thm_10_vi`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- §10 theorem (vi) (p. 256): if `α` and `β` are computable, `α < β` and `φ(α) < 0 < φ(β)`, where
`φ` is a computable (strictly) increasing continuous function (of a computable variable), then
there is a unique computable number `γ` with `α < γ < β` and `φ(γ) = 0`. -/
theorem thm_10_vi (φ : ℝ → ℝ) (hφ : IsCompFnCV φ)
    (hmono : ∀ a b : ℝ, ComputableNumber a → ComputableNumber b → a < b → φ a < φ b)
    (hcont : ∀ a : ℝ, ComputableNumber a → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ b : ℝ, ComputableNumber b → |b - a| < δ → |φ b - φ a| < ε)
    (α β : ℝ) (hα : ComputableNumber α) (hβ : ComputableNumber β) (hαβ : α < β)
    (hφα : φ α < 0) (hφβ : 0 < φ β) :
    ∃! γ : ℝ, ComputableNumber γ ∧ α < γ ∧ γ < β ∧ φ γ = 0 := by sorry

end Turing1936
