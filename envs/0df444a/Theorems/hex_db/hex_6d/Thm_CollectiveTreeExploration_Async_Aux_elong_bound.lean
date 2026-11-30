-- Prove2me | Theorems.hex_db.hex_6d.Thm_CollectiveTreeExploration_Async_Aux_elong_bound
-- name    : CollectiveTreeExploration.Async.Aux.elong_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:59:47.301803+00:00
-- url     : https://prove2.me/theorems/db6d16c4-a9f6-4312-ad46-8f4a32bd66c1
-- title:
--   Integrated elongation inequality for the fractional minimizer
-- statement:
--   Let $T$ be a tree of the continuous tree-mining game, $k\ge 2$, $\varepsilon=\log(4/3)/\log(2k)$, and for $s\ge 0$ let $T(s)$ be $T$ with the edge $(p_l,l)$ of a non-root leaf $l$ elongated by $s$. Write $y(s)$ for the minimizer of the multiscale power regularizer on $T(s)$ and $\Phi(s)=\Phi_{T(s)}(y(s))$. Assume every leaf of $T$ carries mass $y_\ell(0)\ge 1/2$ and that $y_l(s)\ge 1/2$ for $0\le s<\tau$.
--
--   Then the cumulative cost of $y$ over the elongation — the service cost $\int_0^\tau y_l(s)\,ds$ plus the movement of $s\mapsto y(s)$ measured in the current metric — satisfies
--
--   $$C_y([0,\tau])\ \le\ \frac{32\log(2k)}{\varepsilon}\,\bigl(\Phi(\tau)-\Phi(0)\bigr).$$
--
--   This is the integrated form of (Elongation Eq.), which shows that inequality (6) of Proposition 3.3 is preserved by elongations.
--
--   **Formalization Note** The movement is the weighted total variation `variation` of the trajectory (supremum over partitions, metric at the left endpoint of each interval), and the cost is an extended nonnegative real (`elongCost`).
-- source:
--   Cosson–Massoulié, Polylogarithmic Collective Tree Exploration, STOC 2027 submission #263, §3.3 p.9 (Elongation Eq.) and p.11 (its proof from Lemmas 3.4 and 3.8)

import Mathlib
import Definitions.hex_40.hex_15.Def_CollectiveTreeExploration_Async_PowerRegularizer
import Definitions.hex_04.hex_49.Def_CollectiveTreeExploration_Async_TreeMining

namespace CollectiveTreeExploration.Async.Aux

open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async

/-- Integrated (Elongation Eq.) (§3.3, p.9 and p.11): while the leaf edge `(p_l, l)` is elongated
for a duration `τ`, if every leaf carries fractional mass at least `1/2` at the start and the
elongated leaf keeps mass at least `1/2` before time `τ`, then the cost of the fractional
minimizer — service `∫ y_l` plus movement — is at most `(32 log(2k)/ε) ΔΦ`. -/
theorem elong_bound (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l : ℕ)
    (hl : l ∈ T.leaves) (hlr : l ≠ T.root) (τ : ℝ) (hτ : 0 ≤ τ)
    (hy0 : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ)
    (hyl : ∀ s ∈ Set.Ico 0 τ, (1 / 2 : ℝ) ≤ (T.elongAt l s).fracMin k l) :
    T.elongCost l τ (fun s => (T.elongAt l s).fracMin k) ≤
      ENNReal.ofReal (32 * Real.log (2 * (k : ℝ)) / eps k *
        ((T.elongAt l τ).Phi k ((T.elongAt l τ).fracMin k) - T.Phi k (T.fracMin k))) := by sorry

end CollectiveTreeExploration.Async.Aux
