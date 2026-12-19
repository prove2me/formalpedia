-- Prove2me | Theorems.hex_ee.hex_bd.Thm_AutobidInapprox_welfare_loss_le_inefficient_winners_spread_reserves
-- name    : AutobidInapprox.welfare_loss_le_inefficient_winners_spread_reserves
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:56:10.414855+00:00
-- url     : https://prove2.me/theorems/eebdc884-0754-561f-99c4-9886caa8bbf9
-- title:
--   With reserves and signals: $\kappa(\mathrm{OPT}-\mathrm{Wel})\le(\kappa-1)\mathrm{Wel}_{\mathrm{ineff}}$
-- statement:
--   This result extends the multiplier-spread form of the inefficient-winners welfare bound to autobidding equilibria with arbitrary reserve prices and signals.
--
--   Let $(m,x)$ be an autobidding equilibrium on an instance with nonnegative values, with arbitrary item reserve prices and bidder-specific signals (Remark 2.2, Definition 3.16). Suppose its multipliers are within a factor $\kappa\ge1$ of each other, and that every item is fully allocated. Call $i$ an *inefficient winner* if $x_{ij}>0$ for some item $j$ with $v_{ij}<\max_{i'}v_{i'j}$. Then
--
--   $$
--   \kappa\,\bigl(\mathrm{OPT}-\mathrm{Wel}(x)\bigr)\le(\kappa-1)\sum_{i\ \text{inefficient winner}}\sum_jx_{ij}v_{ij}.
--   $$
--
--   With $\kappa=M$ this gives the cap form $M(\mathrm{OPT}-\mathrm{Wel})\le(M-1)W_{\mathrm{ineff}}$. Without the factor $(\kappa-1)/\kappa$, it is the bound $\mathrm{OPT}-\mathrm{Wel}\le W_{\mathrm{ineff}}$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Remark 2.2, Definition 3.16 (p. 17), and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Multiplier-spread inefficient-winner bound with arbitrary reserve prices and signals**
(Definition 2.1, p. 8, Remark 2.2 and Definition 3.16, p. 17, of arXiv:2602.09110v1, with the
argument of Proposition 2.6, p. 9, and its proof in Section A.1, p. 26). Let `(m, x)` be an
autobidding equilibrium, with arbitrary item reserve prices and bidder signals, on an instance with
nonnegative values, whose multipliers are within a factor `κ ≥ 1` of each other, and suppose every
item is fully allocated. Call `i` an *inefficient winner* if `x_{ij} > 0` for some item `j` with
`v_{ij} < max_{i'} v_{i'j}`. Then
`κ (OPT - Wel(x)) ≤ (κ - 1) Σ_{i inefficient winner} Σ_j x_{ij} v_{ij}`. -/
theorem welfare_loss_le_inefficient_winners_spread_reserves {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (hfull : ∀ j, ∑ i, x i j = 1) (κ : ℝ) (hκ1 : 1 ≤ κ)
    (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * (I.optAllocWelfare - I.welfare x) ≤
      (κ - 1) * ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
  sorry

end AutobidInapprox
