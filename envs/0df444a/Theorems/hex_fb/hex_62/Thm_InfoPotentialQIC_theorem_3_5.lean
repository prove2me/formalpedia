-- Prove2me | Theorems.hex_fb.hex_62.Thm_InfoPotentialQIC_theorem_3_5
-- name    : InfoPotentialQIC.theorem_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:21.398147+00:00
-- url     : https://prove2.me/theorems/fb62f46c-4bbb-50fa-80de-5c1be6f61b40
-- title:
--   Theorem 3.5 — potential increments are bounded by conditional mutual information
-- statement:
--   Let $\omega_{TKC}$ be any state and $\alpha_T$ a positive definite density operator (not necessarily $\omega_T$). Then
--   $$0\le V(\omega_{TKC},T,KC)-V(\omega_{TK},T,K)\le\tfrac92\,I(T:C\mid K)_\omega .$$
--
--   Differences from the source:
--   - reading: log (base unspecified) in S, I, QIC (Definition 2.1) → log₂ (bits); reason: Lemma 6.1 (1 − F ≤ I(X:B)) is false in nats (orthogonal pure states give 1 > ln 2); all statements are consistent in bits, the paper's convention for qubit counts
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Theorem 3.5, p. 12

import Mathlib
import Definitions.hex_ff.hex_d9.Def_InfoPotentialQIC_Potential

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Theorem 3.5, p. 12. Let `ω_TKC` be any state and `α_T` a
positive definite density operator. Then
`0 ≤ V(ω_TKC, T, KC) − V(ω_TK, T, K) ≤ (9/2) I(T : C | K)_ω` (bits). -/
theorem theorem_3_5 {T K C : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] (α : Matrix T T ℂ) (hα : IsPosDefDensity α)
    (ω : Matrix (T × (K × C)) (T × (K × C)) ℂ) (hω : IsDensity ω) :
    0 ≤ infoPotential α ω - infoPotential α (traceC ω) ∧
      infoPotential α ω - infoPotential α (traceC ω) ≤ 9 / 2 * condMutualInfo ω := by sorry

end InfoPotentialQIC
