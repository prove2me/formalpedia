-- Prove2me | Theorems.hex_f1.hex_0a.Thm_RegretMatching_Main_step_M10
-- name    : RegretMatching.Main.step_M10
-- status  : Proved
-- author  : @mikedeng1
-- created : 2026-10-06T23:06:08.330007+00:00
-- url     : https://prove2.me/theorems/f10ab495-2686-4737-8f6e-a16b0ced131c
-- title:
--   Step M10, Appendix, p. 1145 — lim_{n→∞} ρ_{t_n} = 0 almost surely
-- statement:
--   Fix a finite game with payoff bounds $M^i$ and $\mu>2M^i(m^i-1)$ for all $i$, an initial mixed action $p_1$, and a play of regret matching (2.2) on a probability space $(\Omega,P)$. Then for every player $i$, with $t_n=\lfloor n^{5/3}\rfloor$,
--   $$\lim_{n\to\infty}\rho_{t_n}=0\qquad\text{almost surely.}$$
--
--   **Formalization Note.** The sequence is indexed as $n\mapsto\rho_{t_{n+1}}$, $n=0,1,\dots$, which is the paper's sequence $(\rho_{t_n})_{n\ge1}$.
-- source:
--   Hart and Mas-Colell, A simple adaptive procedure leading to correlated equilibrium, Econometrica 68 (2000), p. 1145, Appendix, Step M10; proof p. 1149

import Mathlib
import Definitions.hex_59.hex_e8.Def_RegretMatching_Main_Setting

open MeasureTheory ProbabilityTheory Filter Topology

namespace RegretMatching.Main

theorem step_M10
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (u : ι → (∀ i, S i) → ℝ) (M : ι → ℝ) (hM : ∀ i s, |u i s| ≤ M i)
    (μ : ℝ) (hμ : ∀ i, 2 * M i * ((Fintype.card (S i) : ℝ) - 1) < μ)
    (p₁ : ∀ i, S i → ℝ) (hp₁ : ∀ i, p₁ i ∈ stdSimplex ℝ (S i))
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (play : ℕ → Ω → (∀ i, S i)) (hplay : IsPlay (rmMixed u μ p₁) P play)
    (i : ι) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => rho u i (hist play (tSeq (n + 1)) ω)) atTop (𝓝 0) := by sorry

end RegretMatching.Main
