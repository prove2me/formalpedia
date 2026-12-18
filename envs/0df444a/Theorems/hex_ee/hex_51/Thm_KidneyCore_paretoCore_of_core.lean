-- Prove2me | Theorems.hex_ee.hex_51.Thm_KidneyCore_paretoCore_of_core
-- name    : KidneyCore.paretoCore_of_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:09:24.429483+00:00
-- url     : https://prove2.me/theorems/ee51b419-1bd4-591f-85ff-52c045cf2375
-- title:
--   A supplemented-core exchange can be upgraded to a Pareto-optimal one
-- statement:
--   Let $(G,\Delta,\{V^i,U^i\}_{i\in N})$ be a finite partition exchange economy and $d\in\mathbb N$. If the $d$-supplemented core is nonempty, i.e. there are a set $V^0$ of at most $d$ additional altruistic donors and an exchange $E^*$ in $G+V^0$ that no coalition blocks, then there is also an exchange $E^{**}$ in the **same** augmented graph $G+V^0$ that belongs to the $V^0$-supplemented core and is Pareto optimal among all exchanges of $G+V^0$.
--
--   This is the final step of the proofs of Theorems 2, 3, 4 and 7: among the exchanges that weakly improve every organization relative to $E^*$, one maximizing total utility is Pareto optimal, and it is still unblocked because each organization's utility only increased.
--
--   **Formalization Note** Pareto optimality is `ParetoOptimal E A X`, comparing exchanges in the same augmentation `A` with the same donor set `Fin k`.
-- source:
--   Gergely Csáji and Thành Nguyen, Core-Stable Kidney Exchange via Altruistic Donors, arXiv:2602.10725v2, proof of Theorem 2, p. 14 (last paragraph); also proofs of Theorems 4 and 7 (pp. 16, 48).

import Definitions.hex_dc.hex_04.Def_KidneyCore_ParetoOptimal

namespace KidneyCore

theorem paretoCore_of_core {Org V : Type*} [Fintype Org] [Fintype V]
    (E : Economy Org V) (d : ℕ) (h : HasSupplementedCoreAtMost E d) :
    HasParetoSupplementedCoreAtMost E d := by sorry

end KidneyCore
