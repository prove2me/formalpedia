-- Prove2me | Theorems.hex_e5.hex_91.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_init_clamp
-- name    : PowerOfDUniversality.Diffusion.proposition_5_1_init_clamp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:07:49.166671+00:00
-- url     : https://prove2.me/theorems/e591ae5a-ea3d-5a34-b9c6-ee22eb18f185
-- title:
--   Claim (i) of Prop. 5.1: the clamped initial state of the $(N-n)$-server system has the same initial law
-- statement:
--   Let $(Q^{(j)}(0))_{j\ge1}$ be the initial occupancy states of a Halfin–Whitt sequence of systems with $N_j\to\infty$ servers, as in Theorem 2.4. In particular the diffusion-scaled initial vectors
--   $$\bar Q^{(j)}(0)=\Bigl(-\tfrac{N_j-Q^{(j)}_1(0)}{\sqrt{N_j}},\ \tfrac{Q^{(j)}_2(0)}{\sqrt{N_j}},\dots,\tfrac{Q^{(j)}_k(0)}{\sqrt{N_j}}\Bigr)$$
--   converge in distribution to a probability measure $\nu$ on $\mathbb R^k$. Let $n_j\ge0$ be integers with $n_j/\sqrt{N_j}\to0$, put $\bar N_j=N_j-n_j$, and clamp every count at $\bar N_j$:
--   $$\tilde Q^{(j)}_\ell=\min\bigl(Q^{(j)}_\ell(0),\bar N_j\bigr),\qquad \ell\ge0 .$$
--   Then the clamped states, diffusion-scaled with $\bar N_j$ servers, have the same limit law: for every bounded continuous $g:\mathbb R^k\to\mathbb R$,
--   $$\mathbb E\,g\Bigl(-\tfrac{\bar N_j-\tilde Q^{(j)}_1}{\sqrt{\bar N_j}},\ \tfrac{\tilde Q^{(j)}_2}{\sqrt{\bar N_j}},\dots,\tfrac{\tilde Q^{(j)}_k}{\sqrt{\bar N_j}}\Bigr)\longrightarrow\int g\,d\nu .$$
--
--   In Claim (i) of the proof of Proposition 5.1 the MJSQ$(n(N))$ scheme with $N$ servers is identified with the ordinary JSQ policy with $\bar N=N-n(N)$ servers, to which Theorem 2.4 is then applied. The clamped state has at least $n$ idle servers and is a valid occupancy state for $\bar N$ servers. This statement shows that it still satisfies the initial-state hypothesis of Theorem 2.4. By the $\ell_1$ bound of Proposition 3.5 (for different initial states), clamping changes the occupancy process in $\ell_1$ by at most $(k+1)\,n=o(\sqrt N)$ at all times (levels $0,\dots,k$ each change by at most $n$).
--
--   **Formalization Note** Coordinate $i$ of `Fin k` is level $i+1$. `diffScaled` performs the scaling, and the convergence in distribution is stated through integrals of bounded continuous functions, as in `IsHWSequence.init_conv`.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1, Claim (i) (identification with JSQ on N-n(N) servers), together with the initial-state hypotheses of Theorem 2.4, p. 7

import Mathlib
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Initial states in Claim (i) of the proof of Proposition 5.1** (Mukherjee, Borst,
van Leeuwaarden & Whiting, arXiv:1612.00723v2, p. 32: MJSQ(n(N)) with `N` servers "can be thought of
as the ordinary JSQ policy with `N̄ = N − n(N)` servers"; the initial-state hypotheses of
Theorem 2.4, p. 7). Let a Halfin–Whitt sequence with server counts `Ns j` satisfy the initial-law
condition of Theorem 2.4, and let `n j / √(Ns j) → 0`. Clamp every queue-length count at
`N̄ = Ns j − n j`, i.e. `Q̃_l = min(Q_l, N̄)`. Then the diffusion-scaled initial vectors of the
clamped states, scaled with `N̄` servers, converge in distribution to the same law `ν`. -/
theorem proposition_5_1_init_clamp (β : ℝ) (b : ℕ∞) (k : ℕ) (ν : Measure (Fin k → ℝ))
    (Ns d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)]
    (P : ∀ j, Measure (Ω j)) (Q₀ : ∀ j, Ω j → ℕ → ℕ) (E : ∀ j, Ω j → ℕ → ℝ)
    (M : ∀ j, Ω j → ℕ → Mark) (h : IsHWSequence β b k ν Ns d lam P Q₀ E M) (n : ℕ → ℕ)
    (hn : Tendsto (fun j => (n j : ℝ) / Real.sqrt (Ns j)) atTop (𝓝 0)) :
    ∀ g : BoundedContinuousFunction (Fin k → ℝ) ℝ,
      Tendsto (fun j => ∫ ω, g (fun i : Fin k =>
        diffScaled (Ns j - n j) (fun l => min (Q₀ j ω l) (Ns j - n j)) ((i : ℕ) + 1)) ∂(P j))
        atTop (𝓝 (∫ x, g x ∂ν)) := by sorry

end PowerOfDUniversality.Diffusion
