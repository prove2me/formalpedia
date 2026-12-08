-- Prove2me | Theorems.hex_e2.hex_87.Thm_SteeringCondExp_proposition_22
-- name    : SteeringCondExp.proposition_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:33:11.206023+00:00
-- url     : https://prove2.me/theorems/e287a9dd-fe6b-547c-9f77-cdfd9b111d2e
-- title:
--   Proposition 22 — Kadison–Schwarz inequality for unital positive maps between JB-algebras
-- statement:
--   **Kadison–Schwarz inequality for JB-algebras.** If $\varphi:N\to M$ is a unital positive map between JB-algebras (no continuity or normality assumed), then
--   $$\varphi(a^2)\ge\varphi(a)^2,\qquad a\in N. \tag{50}$$
--
--   Differences from the source:
--   - encoding: x ≥ 0 in a JB-algebra (σ(x) ⊂ [0, ∞) in C(x)) → x = y ∘ y for some y (in N₀ for positivity in N₀); reason: in a JB-algebra the positive cone is exactly the set of squares [58, 3.3]; no instance changes
-- source:
--   arXiv:2608.10783v1, Proposition 22, p. 20 (PDF page 20)

import Mathlib
import Definitions.hex_71.hex_b0.Def_SteeringCondExp_JBAlgebra

open SteeringCondExp.JB SteeringCondExp.JB.JBAlgebra

namespace SteeringCondExp

/-- Proposition 22 (Kadison–Schwarz inequality for JB-algebras, arXiv:2608.10783v1, p. 20,
Eq. (50)): every unital positive map `φ : N → M` between JB-algebras satisfies
`φ(a²) ≥ φ(a)²` for all `a ∈ N`. No continuity or normality of `φ` is assumed. -/
theorem proposition_22 {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [JBAlgebra N] {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
    [JBAlgebra M] (φ : N →ₗ[ℝ] M) (hφu : IsUnitalMap φ) (hφp : IsPositiveMap φ) (a : N) :
    Le (jbmul (φ a) (φ a)) (φ (jbmul a a)) := by sorry

end SteeringCondExp
