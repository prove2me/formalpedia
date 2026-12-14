-- Prove2me | Theorems.hex_e2.hex_69.Thm_SimpleOmega94_dual_fourier_mixing
-- name    : SimpleOmega94.dual_fourier_mixing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T10:02:44.762662+00:00
-- url     : https://prove2.me/theorems/e269efa4-83d7-54f4-8aa0-7b68ba8b1b02
-- title:
--   Dual-Fourier mixing family in GL_mu(F_2) (Lemma 7.3)
-- statement:
--   Let $\mu \ge 1$ and $0 \le \rho \le \mu$ be integers, and set $r = 2^\rho$, $\rho' = \min(\mu, \lceil\log_2(2\mu r)\rceil)$, and $Q = 2^{\rho'}$. There exists a nonempty finite family $\mathcal{H} \subseteq \mathrm{GL}_\mu(\mathbb{F}_2)$ of size $|\mathcal{H}| \le \min(Q(Q-1), 16\mu^2 r^2)$ such that for every function $g : \mathbb{F}_2^\mu \to \mathbb{R}$ and every integer $k \in [\mu - \rho, \mu)$ with $d := \mu - k$, letting $S_\Theta(c) := \sum_{\pi_k(\Theta x) = c} g(x)$ denote the fiber sums of $g$ under projection $\pi_k : \mathbb{F}_2^\mu \to \mathbb{F}_2^k$ onto the first $k$ coordinates, the average coset variance $V_k(\Theta) := \sum_{c \in \mathbb{F}_2^k} (S_\Theta(c) - \overline{S})^2$ and collision energy $U_k(\Theta) := \sum_{c \in \mathbb{F}_2^k} S_\Theta(c)^2 - \sum_{x \in \mathbb{F}_2^\mu} g(x)^2$ satisfy
--   $$\frac{1}{|\mathcal{H}|} \sum_{\Theta \in \mathcal{H}} V_k(\Theta) \le \left(1 + \frac{2^d}{2r}\right) \sum_{x \in \mathbb{F}_2^\mu} g(x)^2, \qquad \frac{1}{|\mathcal{H}|} \sum_{\Theta \in \mathcal{H}} U_k(\Theta) \le 2^{-k}\left(\sum_{x \in \mathbb{F}_2^\mu} g(x)\right)^2 + \frac{2^d}{2r} \sum_{x \in \mathbb{F}_2^\mu} g(x)^2.$$
--
--   This explicit dual-Fourier mixing family supplies the deterministic linear preconditioning used in Bridge 1 (six-site wire halving) to balance bucket loads across coordinate projections.

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

namespace SimpleOmega94

/-- Dual-Fourier mixing family on `𝔽₂^μ` (Lemma 7.3): for `μ ≥ 1`, `ρ ≤ μ`, `r = 2 ^ ρ`,
`ρ' = min μ (Nat.clog 2 (2 * μ * r))`, and `Q = 2 ^ ρ'`, there exists a nonempty family
`H` of linear automorphisms of `𝔽₂^μ` of size at most `min (Q * (Q - 1)) (16 * μ ^ 2 * r ^ 2)`
whose average coset variance `V_k` and collision energy `U_k` over any projection onto the first
`k ∈ [μ - ρ, μ)` coordinates satisfy the dual-Fourier mixing bounds for every `g : 𝔽₂^μ → ℝ`. -/
theorem dual_fourier_mixing (μ ρ : ℕ) (hμ : 1 ≤ μ) (hρ : ρ ≤ μ) :
    let r : ℕ := 2 ^ ρ
    let ρ' : ℕ := min μ (Nat.clog 2 (2 * μ * r))
    let Q : ℕ := 2 ^ ρ'
    ∃ H : Finset ((Fin μ → ZMod 2) ≃ₗ[ZMod 2] (Fin μ → ZMod 2)),
      H.Nonempty ∧
      H.card ≤ Q * (Q - 1) ∧
      H.card ≤ 16 * μ ^ 2 * r ^ 2 ∧
      ∀ (g : (Fin μ → ZMod 2) → ℝ) (k : ℕ), μ - ρ ≤ k → ∀ (hk_hi : k < μ),
        let d : ℕ := μ - k
        let S : ((Fin μ → ZMod 2) ≃ₗ[ZMod 2] (Fin μ → ZMod 2)) → (Fin k → ZMod 2) → ℝ :=
          fun Θ c =>
            ∑ x ∈ Finset.univ.filter (fun x : Fin μ → ZMod 2 =>
              (fun i : Fin k => Θ x ⟨i.1, Nat.lt_trans i.2 hk_hi⟩) = c), g x
        let Sbar : ℝ := (∑ x : Fin μ → ZMod 2, g x) / (2 ^ k : ℝ)
        let Vk : ((Fin μ → ZMod 2) ≃ₗ[ZMod 2] (Fin μ → ZMod 2)) → ℝ :=
          fun Θ => ∑ c : Fin k → ZMod 2, (S Θ c - Sbar) ^ 2
        let Uk : ((Fin μ → ZMod 2) ≃ₗ[ZMod 2] (Fin μ → ZMod 2)) → ℝ :=
          fun Θ => (∑ c : Fin k → ZMod 2, (S Θ c) ^ 2) - ∑ x : Fin μ → ZMod 2, (g x) ^ 2
        (∑ Θ ∈ H, Vk Θ) / (H.card : ℝ) ≤
          (1 + (2 ^ d : ℝ) / (2 * (r : ℝ))) * ∑ x : Fin μ → ZMod 2, (g x) ^ 2 ∧
        (∑ Θ ∈ H, Uk Θ) / (H.card : ℝ) ≤
          (2 ^ k : ℝ)⁻¹ * (∑ x : Fin μ → ZMod 2, g x) ^ 2 +
            ((2 ^ d : ℝ) / (2 * (r : ℝ))) * ∑ x : Fin μ → ZMod 2, (g x) ^ 2 := by
  sorry

end SimpleOmega94
