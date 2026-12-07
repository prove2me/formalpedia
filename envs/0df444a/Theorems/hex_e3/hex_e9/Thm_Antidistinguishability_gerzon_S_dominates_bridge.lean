-- Prove2me | Theorems.hex_e3.hex_e9.Thm_Antidistinguishability_gerzon_S_dominates_bridge
-- name    : Antidistinguishability.gerzon_S_dominates_bridge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T17:47:52.56548+00:00
-- url     : https://prove2.me/theorems/e3e93cbc-6bcc-55a3-8710-27fe6680b535
-- title:
--   Gerzon Dominance Bridge When $\nu_1 > S$
-- statement:
--   For all integers $S, \mu \in \mathbb{Z}$ with $0 \le \mu \le S$:
--
--   $$8\mu^2 + (S - \mu)^2 \;\le\; 8S^2.$$
--
--   This discharges the boundary branch $\nu_1 > S$ in Lemma 4.2 of the paper, ensuring the Gerzon rank-9 lower bound holds uniformly.
--
--   **Formalization Note** Exact factored difference over `Int` (`ARR-2026-3MMY4DT0Q88FJRNP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Tightness at n=5 and Breakdown for n >= 10 of Pairwise Overlap Bounds for Quantum Antidistinguishability", AIRR.SCIENCE record ARR-2026-3MMY4DT0Q88FJRNP (v1), https://airr.science/papers/ARR-2026-3MMY4DT0Q88FJRNP/ — src/lean/AntidistinguishabilityCore.lean#L517-L532

theorem Antidistinguishability.gerzon_S_dominates_bridge (S mu : Int) (hmu : 0 ≤ mu) (hle : mu ≤ S) :
    8 * (mu * mu) + (S - mu) * (S - mu) ≤ 8 * (S * S) := by sorry
