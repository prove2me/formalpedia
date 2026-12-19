-- Prove2me | Theorems.hex_dd.hex_e0.Thm_AutobidInapprox_approx_welfare_loss_le_inefficient_winners_value_ratio
-- name    : AutobidInapprox.approx_welfare_loss_le_inefficient_winners_value_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:46:53.794238+00:00
-- url     : https://prove2.me/theorems/dde02213-a878-5cd7-8046-40e96a85254d
-- title:
--   Approximate equilibria: $(1-\beta)\rho(\mathrm{OPT}-\mathrm{Wel})\le(\rho-1)\mathrm{Wel}_W$
-- statement:
--   This is the value-ratio form of the inefficient-winner refinement of Proposition 2.6 for the approximate autobidding equilibria of Definition 2.5.
--
--   Let $N$ be a finite nonempty set of autobidders and $S$ a finite set of items, with nonnegative values $v_{ij}\ge0$ whose positive values on each item differ by a factor at most $\rho\ge1$ ($v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$). Let $v^\star_j=\max_{i'}v_{i'j}$, and let $(m,x)$ be a $\beta$-approximate autobidding equilibrium with $0\le\beta<1$. Call $i$ an **inefficient winner** if $x_{ij}>0$ for some item $j$ with $v_{ij}<v^\star_j$, and let $W$ be the set of inefficient winners. Then
--
--   $$
--   (1-\beta)\,\rho\Bigl(\sup_{x^\ast}\mathrm{Wel}(x^\ast)-\mathrm{Wel}(x)\Bigr)\;\le\;(\rho-1)\sum_{i\in W}\sum_{j\in S}x_{ij}v_{ij}.
--   $$
--
--   For $\beta=0$ this is the exact bound $\rho(\mathrm{OPT}-\mathrm{Wel})\le(\rho-1)\mathrm{Wel}_W$. The restriction $\beta<1$ guarantees that a winner with zero value cannot win inefficiently.
--
--   **Formalization Note** Definition 2.5 is `IsApproxEquilibrium β`. The ratio condition is `∀ i i' j, 0 < v i j → v i' j ≤ ρ * v i j`.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Value-ratio inefficient-winner bound for approximate equilibria** (Definition 2.5,
arXiv:2602.09110v1, p. 9, with the proof of Proposition 2.6 in Section A.1, p. 26). Let `(m, x)` be
a `β`-approximate autobidding equilibrium with `0 ≤ β < 1` on an instance with nonnegative values
whose positive values on each item differ by a factor at most `ρ ≥ 1` (`v_{i'j} ≤ ρ v_{ij}` whenever
`v_{ij} > 0`). Call `i` an *inefficient winner* if `x_{ij} > 0` for some item `j` with
`v_{ij} < max_{i'} v_{i'j}`. Then
`(1 - β) ρ (sup_{x*} Wel(x*) - Wel(x)) ≤ (ρ - 1) Σ_{i inefficient winner} Σ_j x_{ij} v_{ij}`. -/
theorem approx_welfare_loss_le_inefficient_winners_value_ratio {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (ρ : ℝ)
    (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    (1 - β) * ρ * (I.optAllocWelfare - I.welfare x) ≤
      (ρ - 1) * ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
  sorry

end AutobidInapprox
