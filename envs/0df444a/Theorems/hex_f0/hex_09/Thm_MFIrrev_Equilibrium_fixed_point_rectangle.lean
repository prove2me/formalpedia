-- Prove2me | Theorems.hex_f0.hex_09.Thm_MFIrrev_Equilibrium_fixed_point_rectangle
-- name    : MFIrrev.Equilibrium.fixed_point_rectangle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:05:01.338159+00:00
-- url     : https://prove2.me/theorems/f009c0c5-670b-5f64-b29c-8b228e826b49
-- title:
--   Fixed point of a continuous antitone self-map of a rectangle
-- statement:
--   Let $L\le U$ in $\mathbb R^2$ (componentwise) and let $\mathcal R:[L_1,U_1]\times[L_2,U_2]\to[L_1,U_1]\times[L_2,U_2]$ be continuous and *antitone*, i.e.
--
--   $$Q\le Q'\ \text{componentwise}\quad\Longrightarrow\quad \mathcal R Q'\le\mathcal R Q\ \text{componentwise}.$$
--
--   Then $\mathcal R$ has a fixed point: there is $Q^\star\in[L_1,U_1]\times[L_2,U_2]$ with $\mathcal RQ^\star=Q^\star$.
--
--   This is the fixed-point step (Step 4) in the existence part of the proof of Theorem 4.1, where it is applied to $\mathcal RQ=\big(\pi_1^{-1}\int x\,p^Q_\infty(dx,1),\ \pi_2^{-1}\int x\,p^Q_\infty(dx,2)\big)$ on the box of Step 3; by Step 1 this map is antitone, and by Step 2 it is continuous. The source invokes Brouwer's fixed point theorem; the statement here is the special case of Brouwer's theorem for rectangles that is needed, with the antitonicity available from Step 1.
--
--   **Formalization Note** Points of $\mathbb R^2$ are functions `Fin 2 → ℝ` with the componentwise order; regime index `0` is the paper's regime 1.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, proof of Theorem 4.1, Existence, Step 4 (p. 24): Brouwer's fixed point theorem applied to Q ↦ RQ on the box of Step 3; antitonicity from Step 1, continuity from Step 2

import Mathlib

namespace MFIrrev.Equilibrium
theorem fixed_point_rectangle (L U : Fin 2 → ℝ) (hLU : ∀ j, L j ≤ U j)
    (R : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hcont : ContinuousOn R (Set.Icc L U)) (hmaps : ∀ Q ∈ Set.Icc L U, R Q ∈ Set.Icc L U)
    (hanti : ∀ Q Q', Q ∈ Set.Icc L U → Q' ∈ Set.Icc L U → Q ≤ Q' → R Q' ≤ R Q) :
    ∃ Q ∈ Set.Icc L U, R Q = Q := by sorry
end MFIrrev.Equilibrium
