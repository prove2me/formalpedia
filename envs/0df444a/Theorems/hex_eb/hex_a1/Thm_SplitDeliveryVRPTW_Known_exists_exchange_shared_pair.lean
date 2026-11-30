-- Prove2me | Theorems.hex_eb.hex_a1.Thm_SplitDeliveryVRPTW_Known_exists_exchange_shared_pair
-- name    : SplitDeliveryVRPTW.Known.exists_exchange_shared_pair
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:14:08.826311+00:00
-- url     : https://prove2.me/theorems/eba1200e-060b-5863-ada7-ec4ecfb512c4
-- title:
--   Dror–Trudeau exchange: two routes sharing two customers
-- statement:
--   **Dror–Trudeau exchange.** Consider an SDVRPTW instance whose travel times and costs satisfy the triangle inequality, and a feasible solution $S$ in which two distinct routes $a \ne b$ both visit two distinct customers $i \ne j$. Then there is a feasible solution $S'$ with
--
--   $$\operatorname{cost}(S') \le \operatorname{cost}(S) \quad\text{and}\quad \sum_{f} |r'_f| < \sum_f |r_f|,$$
--
--   where $|r_f|$ denotes the number of customer visits of route $f$.
--
--   This is the exchange step behind Theorem 1: with $q_a(i)$, $q_b(j)$ the quantities delivered by route $a$ at a visit of $i$ and by route $b$ at a visit of $j$, and $\delta=\min\{q_a(i),q_b(j)\}$, route $a$ delivers $\delta$ less to $i$ and $\delta$ more to $j$, route $b$ the reverse. Loads and total deliveries are unchanged, and one of the two visits becomes empty and is removed by a shortcut.
-- source:
--   Desaulniers, Branch-and-Price-and-Cut for the Split-Delivery Vehicle Routing Problem with Time Windows, Operations Research 58(1):179–192 (2010), https://doi.org/10.1287/opre.1090.0713, p. 181, Section 2, Theorem 1 (Dror–Trudeau 1989, 1990)

import Mathlib
import Definitions.hex_49.hex_43.Def_SplitDeliveryVRPTW_Known_Instance
import Definitions.hex_9f.hex_e2.Def_SplitDeliveryVRPTW_Known_Solution

namespace SplitDeliveryVRPTW.Known

/-- Theorem 1 exchange step (Dror–Trudeau): if two distinct routes of a feasible solution both
visit two distinct customers `i` and `j`, the solution can be replaced by a feasible one with
no larger cost and strictly fewer customer visits in total. -/
theorem exists_exchange_shared_pair {n : ℕ} {I : Instance n} (hTri : I.TriangleInequality)
    (S : Solution I) (hS : S.Feasible) (a b : Fin S.m) (hab : a ≠ b) (i j : Fin n) (hij : i ≠ j)
    (hia : i ∈ (S.routes a).visits) (hib : i ∈ (S.routes b).visits)
    (hja : j ∈ (S.routes a).visits) (hjb : j ∈ (S.routes b).visits) :
    ∃ S' : Solution I, S'.Feasible ∧ S'.cost ≤ S.cost ∧
      (∑ f, (S'.routes f).visits.length) < (∑ f, (S.routes f).visits.length) := by sorry

end SplitDeliveryVRPTW.Known
