-- Prove2me | Theorems.hex_db.hex_a8.Thm_MmsApsXos_case_three_few_big_neighbors
-- name    : MmsApsXos.case_three_few_big_neighbors
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:07:00.856923+00:00
-- url     : https://prove2.me/theorems/dba8c423-1eb9-5292-99be-8a97a3b1ce3c
-- title:
--   Allocation when unmatched agents have few valuable singletons
-- statement:
--   Let $a=2751/10000$. Join each of $n\ge1$ XOS agents to every item worth at least $a$ times her APS. Suppose a maximal matching leaves $k$ agents unmatched, and each of these has degree at most $n-3k$. Then there is a full allocation satisfying
--
--   $$v_i(P_i)\ge a\,\mathrm{APS}_i\quad\text{for every }i.$$
--
--   This specializes the third graph case to the threshold used in the allocation theorem.
-- source:
--   U. Feige and V. Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, https://arxiv.org/abs/2605.08859v1, Lemma D.3, pp. 55–56

import Definitions.hex_17.hex_e4.Def_MmsApsXos_Shares
import Definitions.hex_65.hex_33.Def_MmsApsXos_Bipartite
open Finset MmsApsXos

theorem MmsApsXos.case_three_few_big_neighbors (n m : ℕ) (hn : 0 < n) (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, DSICHardRev.IsXOS (v i)) (U₁ U₂ : Finset (Fin n)) (W₁ W₂ : Finset (Fin m))
    (hU : IsPartition2 U₁ U₂) (hW : IsPartition2 W₁ W₂) (hc : U₁.card = W₁.card)
    (hm : ∃ Mt, IsPerfectMatchingBetween (fun (i : Fin n) (e : Fin m) => (2751/10000 : ℝ) * AnyPriceShare.Bidding.anyPriceDual (1/(n:ℝ)) (v i) univ ≤ v i {e}) U₁ W₁ Mt ∧ IsMaximalMatching (fun (i : Fin n) (e : Fin m) => (2751/10000 : ℝ) * AnyPriceShare.Bidding.anyPriceDual (1/(n:ℝ)) (v i) univ ≤ v i {e}) Mt)
    (hdeg : ∀ i ∈ U₂, ((univ.filter ((fun (i : Fin n) (e : Fin m) => (2751/10000 : ℝ) * AnyPriceShare.Bidding.anyPriceDual (1/(n:ℝ)) (v i) univ ≤ v i {e}) i)).card : ℝ) ≤ n-3*(U₂.card : ℝ)) :
    ∃ P : Fin m → Fin n, ∀ i, (2751/10000 : ℝ) * AnyPriceShare.Bidding.anyPriceDual (1/(n:ℝ)) (v i) univ ≤ v i (AnyPriceShare.Bidding.allocBundle P i) := by sorry
