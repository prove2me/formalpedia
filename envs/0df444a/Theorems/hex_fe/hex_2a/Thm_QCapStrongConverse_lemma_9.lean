-- Prove2me | Theorems.hex_fe.hex_2a.Thm_QCapStrongConverse_lemma_9
-- name    : QCapStrongConverse.lemma_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:08:52.086059+00:00
-- url     : https://prove2.me/theorems/fe2a3b68-0929-5bf6-abcf-48c650c30c02
-- title:
--   Lemma 9 — Holevo tilted states: information-radius identities (51)-(52), saddle pair, (53), Schatten duality (54), purity and exact marginals (57)
-- statement:
--   Fix a finite family of states $\{\omega^x_B\}_x$ with pure extensions $\omega^x_{BE}$ on a common $E$ (in Lean $\omega^x_{BE}=|\varphi_x\rangle\langle\varphi_x|$ for unit vectors $\varphi_x$, $x\in$ `Fin k`, $k\ge1$); comparison states $\sigma_B>0$ are density operators positive on $\mathrm{supp}\sum_x\omega^x_B$. For $0<s<1$ and $\alpha=1/(1-s)$, with $C=C^{(1)}_\alpha(\{\omega^x_B\}_x)$:
--   $$2^{sC}=\min_{\sigma_B>0}\max_x\|\sigma_B^{-s/2}\omega^x_B\sigma_B^{-s/2}\|_\alpha\qquad(51)$$
--   $$=\max_p\inf_{\sigma_B>0}\sum_xp_x\|\sigma_B^{-s/2}\omega^x_B\sigma_B^{-s/2}\|_\alpha.\qquad(52)$$
--   A saddle pair $(p^\star,\sigma^\star_B)$ exists. For every $x$ with $p^\star_x>0$, $\|(\sigma^\star_B)^{-s/2}\omega^x_B(\sigma^\star_B)^{-s/2}\|_\alpha=2^{sC}$ (53). For every $\sigma_B>0$ and $x$, $\|\sigma_B^{-s/2}\omega^x_B\sigma_B^{-s/2}\|_\alpha=\max_{\tau_E}\mathrm{Tr}[\omega^x_{BE}(\sigma_B^{-s}\otimes\tau_E^s)]$ (54). With $\tau^{x,\star}_E$ its maximizer at $\sigma^\star_B$ and the tilted states $\xi^x_{BE}$ (55), $\xi_{XBE}=\sum_xp^\star_x|x\rangle\langle x|\otimes\xi^x_{BE}$, $\tau^\star_{XE}=\sum_xp^\star_x|x\rangle\langle x|\otimes\tau^{x,\star}_E$ (56): each $\xi^x_{BE}$ is pure, and $\xi_B=\sigma^\star_B$, $\xi_{XE}=\tau^\star_{XE}$ (57).
--
--   Differences from the source:
--   - encoding: a finite family $\{\omega^x_B\}_x$ with pure extensions $\omega^x_{BE}$ → unit vectors $\varphi_x$ on $B\otimes E$, $x\in$ `Fin k`, $k\ge1$, $\omega^x_{BE}=|\varphi_x\rangle\langle\varphi_x|$; reason: a finite nonempty label set; pure extensions are rank-one projectors
--   - encoding: comparison states $\sigma_B>0$ (positive on the support, p. 11) → density operators with $\mathrm{supp}\,\sigma=\mathrm{supp}\sum_x\omega^x_B$ (`IsFamComparison`); reason: a positive semidefinite operator is positive on a subspace and zero off it exactly when its range is that subspace
--   - encoding: 'min', 'max', 'saddle pair' → attained extrema stated as existence of an optimizer plus the inequality against all competitors; a saddle pair of the payoff of (52); saddle data include the maximizers $\tau^{x,\star}$ of (54); reason: the lemma asserts attainment; (55) needs the maximizers
--   - encoding: $\xi_{XE}=\tau^\star_{XE}$ → $\sum_xp^\star_x|x\rangle\langle x|\otimes\xi^x_E=\sum_xp^\star_x|x\rangle\langle x|\otimes\tau^{x,\star}_E$; reason: the $XE$ marginal of $\xi_{XBE}$ written as a c-q operator
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Lemma 9, p. 11, Eqs. (51)-(57)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_17.hex_f2.Def_QCapStrongConverse_Tilted

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Lemma 9 (Tilted states).** arXiv:2609.08998v1, Lemma 9, p. 11, Eqs. (51)–(57).
Fix a finite family of pure states `ω^x_BE = |φ_x⟩⟨φ_x|` (`x ∈ Fin k`, `k ≥ 1`), comparison states
`σ_B > 0` meaning density operators positive on `supp Σ_x ω^x_B`, `0 < s < 1`, `α = 1/(1 − s)`,
and `C = C^{(1)}_α({ω^x_B}_x)`. Then
(i) `2^{sC} = min_{σ_B > 0} max_x ‖σ^{−s/2} ω^x_B σ^{−s/2}‖_α` (51), minimum attained;
(ii) `2^{sC} = max_p inf_{σ_B > 0} Σ_x p_x ‖σ^{−s/2} ω^x_B σ^{−s/2}‖_α` (52), maximum attained;
(iii) a saddle pair `(p⋆, σ⋆)` exists (with maximizers `τ^{x,⋆}` of (54));
(iv) `‖σ⋆^{−s/2} ω^x_B σ⋆^{−s/2}‖_α = 2^{sC}` for every saddle pair and every `x` with `p⋆_x > 0` (53);
(v) `‖σ^{−s/2} ω^x_B σ^{−s/2}‖_α = max_{τ_E} Tr[ω^x_BE(σ^{−s} ⊗ τ^{s})]` for every `σ_B > 0` and
`x`, maximum attained (54);
(vi) for all saddle data, every `ξ^x_BE` (55) is pure, and
(vii) `ξ_B = σ⋆` and `ξ_XE = τ⋆_XE` (57), where `ξ_XBE`, `τ⋆_XE` are as in (56). -/
theorem lemma_9 {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {k : ℕ} (hk : 0 < k) (φ : Fin k → (B × E → ℂ)) (hφ : ∀ x, IsUnitVec (φ x))
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    -- (i) Eq. (51)
    ((∃ σ : Matrix B B ℂ, IsFamComparison φ σ ∧
        radiusObj φ s σ = (2 : ℝ) ^ (s * famRenyiHolevo (1 / (1 - s)) φ)) ∧
      ∀ σ : Matrix B B ℂ, IsFamComparison φ σ →
        (2 : ℝ) ^ (s * famRenyiHolevo (1 / (1 - s)) φ) ≤ radiusObj φ s σ) ∧
    -- (ii) Eq. (52)
    ((∃ p : Fin k → ℝ, IsProbVec p ∧
        saddleInf φ s p = (2 : ℝ) ^ (s * famRenyiHolevo (1 / (1 - s)) φ)) ∧
      ∀ p : Fin k → ℝ, IsProbVec p →
        saddleInf φ s p ≤ (2 : ℝ) ^ (s * famRenyiHolevo (1 / (1 - s)) φ)) ∧
    -- (iii) a saddle pair exists
    (∃ (p : Fin k → ℝ) (σ : Matrix B B ℂ) (τ : Fin k → Matrix E E ℂ), IsSaddleData φ s p σ τ) ∧
    -- (iv) Eq. (53)
    (∀ (p : Fin k → ℝ) (σ : Matrix B B ℂ), IsSaddlePair φ s p σ → ∀ x, 0 < p x →
      normTerm s σ (famB φ x) = (2 : ℝ) ^ (s * famRenyiHolevo (1 / (1 - s)) φ)) ∧
    -- (v) Eq. (54), Schatten duality with attained maximum
    (∀ σ : Matrix B B ℂ, IsFamComparison φ σ → ∀ x,
      normTerm s σ (famB φ x) = tiltMax (ketbra (φ x)) s σ ∧
        ∃ τ : Matrix E E ℂ, IsDensity τ ∧
          tiltObj (ketbra (φ x)) s σ τ = tiltMax (ketbra (φ x)) s σ) ∧
    -- (vi), (vii) purity and exact marginals (57)
    (∀ (p : Fin k → ℝ) (σ : Matrix B B ℂ) (τ : Fin k → Matrix E E ℂ), IsSaddleData φ s p σ τ →
      (∀ x, IsPure (xiLetter φ s σ τ x)) ∧
      ptraceLeft (xiXB φ s p σ τ) = σ ∧
      cqState p (fun x => ptraceLeft (xiLetter φ s σ τ x)) = cqState p τ) := by sorry

end QCapStrongConverse
