-- Prove2me | Theorems.hex_f6.hex_ad.Thm_UnifiedStrongConverse_lemma_7
-- name    : UnifiedStrongConverse.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:31:50.841805+00:00
-- url     : https://prove2.me/theorems/f6adc3ac-33e8-532c-b57c-dd72a2dd3a90
-- title:
--   Lemma 7 — quantum Sibson identity
-- statement:
--   For any state $\rho^{AB}$, any state $\sigma^B$ and the Rényi divergence $D_\lambda$ (7) of order $\lambda\in(0,2]\setminus\{1\}$:
--   $$D_\lambda(\rho^{AB}\|1\otimes\sigma^B)=D_\lambda(\sigma^*\|\sigma^B)+\frac\lambda{\lambda-1}\log\mathrm{Tr}[\mathrm{Tr}_A(\rho^{AB})^\lambda]^{1/\lambda},\qquad\sigma^*=\frac{[\mathrm{Tr}_A(\rho^{AB})^\lambda]^{1/\lambda}}{\mathrm{Tr}[\mathrm{Tr}_A(\rho^{AB})^\lambda]^{1/\lambda}}.$$
--   Both sides take values in $[-\infty,+\infty]$; they are $+\infty$ together (for $\lambda>1$ exactly when $\mathrm{supp}\,\rho^B\not\subseteq\mathrm{supp}\,\sigma^B$).
--
--   Differences from the source:
--   - encoding: Rényi divergence of order $\lambda\in[0,2]\setminus\{1\}$ → $\lambda\in(0,2]\setminus\{1\}$; reason: nondegeneracy: (A16)-(A17) contain $1/\lambda$, undefined at $\lambda=0$
--   - encoding: support conventions left implicit → powers on the support; $D_\lambda=+\infty$ for $\lambda>1$ off support and when the trace vanishes for $\lambda<1$; values in `EReal`; reason: standard conventions; the identity holds with both sides infinite together
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Lemma 7, p. 19, Eqs. (A16)-(A17)

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

/-- **Lemma 7** (quantum Sibson identity; arXiv:1205.1712v3, Lemma 7, p. 19, Eqs. (A16)-(A17)).
For a state `ρ^{AB}`, any state `σ^B` and the Rényi divergence `D_λ` (7) of order
`λ ∈ (0, 2] \ {1}` (values in `[−∞, +∞]`; both sides are `+∞` together): `D_λ(ρ^{AB}‖1 ⊗ σ^B) = D_λ(σ*‖σ^B) + λ/(λ−1) log Tr[Tr_A (ρ^{AB})^λ]^{1/λ}`,
with `σ* = [Tr_A (ρ^{AB})^λ]^{1/λ} / Tr[Tr_A (ρ^{AB})^λ]^{1/λ}`. -/
theorem lemma_7 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensity ρ) (σ : Matrix B B ℂ) (hσ : IsDensity σ)
    (l : ℝ) (hl : l ∈ Set.Ioc (0 : ℝ) 2) (hl1 : l ≠ 1) :
    let ξ : Matrix B B ℂ := mpow (ptrA (mpow ρ l)) (1 / l)
    renyiPetz l ρ ((1 : Matrix A A ℂ) ⊗ₖ σ) =
      renyiPetz l (((ξ.trace.re : ℝ) : ℂ)⁻¹ • ξ) σ +
        ((l / (l - 1) * Real.log ξ.trace.re : ℝ) : EReal) := by sorry

end UnifiedStrongConverse
