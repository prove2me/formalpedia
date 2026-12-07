-- Prove2me | Theorems.hex_e7.hex_bd.Thm_TuzaStrongInduction_thm12_old_opp_subcase_2a
-- name    : TuzaStrongInduction.thm12_old_opp_subcase_2a
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T16:18:01.832641+00:00
-- url     : https://prove2.me/theorems/e7bd12fe-335a-5eb1-91c8-462e651a6f69
-- title:
--   Elimination of Non-Private Old Opposite Edges (Subcase 2a)
-- statement:
--   Let $V$ be a vertex type and consider vertices $u, v, x, y, a, b \in V$ representing a book triangle $(u, v, x)$ sharing a non-private old opposite edge with an auxiliary configuration $(a, b, y)$ under the unordered edge relation `sameEdge`.
--
--   Under the distinctness hypotheses of Subcase 2a (where the opposite edge $\{x, y\}$ collides with $\{a, b\}$ while the incident spine edges remain distinct from the packed triangle edges), the configuration derives a contradiction (`False`):
--
--   $$\text{Subcase 2a incidence and distinctness hypotheses} \implies \bot.$$
--
--   Together with Subcase 2b, this eliminates non-private old opposite edges in five lines, yielding the structural bound $h_1 + k_{\mathrm{old}} \le h$ without helper arborescences.
--
--   **Formalization Note** Polymorphic over $V : \mathrm{Type}$ using `sameEdge` from `Def_TuzaStrongInduction` (`ARR-2026-44H4743DA58AGA2Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Strong Induction on the Old-Edge Core and Multiplicity Privacy: Breaking the 81/29 Barrier for Tuza's Conjecture", AIRR.SCIENCE record ARR-2026-44H4743DA58AGA2Q (v1), https://airr.science/papers/ARR-2026-44H4743DA58AGA2Q/ — src/TuzaStrongInduction.lean#L245-L259

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction

theorem TuzaStrongInduction.thm12_old_opp_subcase_2a {V : Type}
    (ui xi yi z uj xj yj : V)
    (h_ui_xi : ui ≠ xi) (h_ui_yi : ui ≠ yi)
    (h_z_xi : z ≠ xi) (h_z_yi : z ≠ yi)
    (h_opp : sameEdge xi yi uj xj)
    (h_hit : sameEdge ui z uj yj) : False := by sorry
