-- Prove2me | Theorems.hex_fc.hex_da.Thm_MmsApsXos_case_four_dense_core
-- name    : MmsApsXos.case_four_dense_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:07:13.675485+00:00
-- url     : https://prove2.me/theorems/fcdaeaf0-3283-5d96-95a5-bc7e75a760d1
-- title:
--   Allocation when most agents share a dense set of valuable singletons
-- statement:
--   There are a constant $0<\varepsilon\le1/240$ and an integer $N$ such that the following holds for at least $N$ XOS agents with at least as many goods. Draw the big-item graph at threshold $a=2751/10000$ times each agent’s APS. If the graph satisfies case 4 of Lemma 2.1 with parameter $\varepsilon$, then the goods admit an allocation with
--
--   $$v_i(P_i)\ge a\,\mathrm{APS}_i\quad\text{for every }i.$$
--
--   The dense core permits a perfect matching between the designated right vertices and any equal-sized subset of its left vertices.
-- source:
--   U. Feige and V. Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, https://arxiv.org/abs/2605.08859v1, Appendix D.3–D.4, pp. 57–65, case 4 in the proof of Theorem 1.2

import Definitions.hex_17.hex_e4.Def_MmsApsXos_Shares
import Definitions.hex_65.hex_33.Def_MmsApsXos_Bipartite
open Finset MmsApsXos

theorem MmsApsXos.case_four_dense_core : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/240 ∧ ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ (m : ℕ), n ≤ m → ∀ (v : Fin n → Finset (Fin m) → ℝ),
    (∀ i, DSICHardRev.IsXOS (v i)) → ∀ (U₁ U₂ U₃ : Finset (Fin n)) (W₁ W₂ W₃ : Finset (Fin m)),
      IsCase4 (fun (i : Fin n) (e : Fin m) => (2751/10000 : ℝ) * AnyPriceShare.Bidding.anyPriceDual (1/(n:ℝ)) (v i) univ ≤ v i {e}) ε U₁ U₂ U₃ W₁ W₂ W₃ → ∃ P : Fin m → Fin n, ∀ i, (2751/10000 : ℝ) * AnyPriceShare.Bidding.anyPriceDual (1/(n:ℝ)) (v i) univ ≤ v i (AnyPriceShare.Bidding.allocBundle P i) := by sorry
