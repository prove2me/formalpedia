-- Prove2me | Theorems.hex_ed.hex_2a.Thm_ReputationExit_connected_nash_single_short_run_player
-- name    : ReputationExit.connected_nash_single_short_run_player
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:24:44.204571+00:00
-- url     : https://prove2.me/theorems/ed2a2cc4-d163-593b-8562-a8ff45e65639
-- title:
--   With one short-run player, every Nash set $N(\gamma)$ is connected
-- statement:
--   This is part of footnote 8 of Luo, *Reputation in the Shadow of Exit* (Section 2.1, p. 7). The source states the standing assumption "Throughout, I assume that $N(\beta c^*)$ is connected, where $\beta c^*$ places probability $\beta$ on $c^*$ and $1-\beta$ on $0$", and footnote 8 adds: "This is automatically satisfied whenever $N$ is single-valued and continuous, or with a single short-run player, as in both applications." This theorem proves the single-player case.
--
--   Let $G$ be a stage game with exactly one short-run player, whose action space $A$ is a topological space with its Borel (or finer) $\sigma$-algebra. Mixed actions are Borel probability measures on $A$ with the weak topology. For a long-run lottery $\gamma\in\Delta(C)$, the Nash correspondence is
--   $$N(\gamma)=\Big\{\alpha\in\Delta(A):\ \operatorname{supp}(\alpha)\subseteq\operatorname*{argmax}_{a\in A}\ \mathbb E_{c\sim\gamma}\,u(a,c)\Big\}.$$
--   Then:
--
--   1. for every $\gamma\in\Delta(C)$, the set $N(\gamma)$ is (pre)connected;
--   2. in particular, $N(\beta c^*)$ is (pre)connected for every $\beta\in[0,1]$, i.e. the standing connectedness assumption holds.
--
--   **Formalization Note.** Lean's `IsPreconnected` also allows the empty set, which corresponds to the convention that $\emptyset$ is connected.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 2.1, p. 7 (connectedness of N(βc*)) and footnote 8

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, Section 2.1, p. 7, footnote 8: the standing assumption that N(βc*) is connected "is automatically satisfied ... with a single short-run player". -/
theorem connected_nash_single_short_run_player {A : Fin 1 → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, OpensMeasurableSpace (A i)]
    (G : StageGame 1 A Y) (cstar : G.C) :
    (∀ γ : PMF G.C, IsPreconnected (G.nash γ)) ∧ G.ConnectedNash cstar := by sorry

end ReputationExit
