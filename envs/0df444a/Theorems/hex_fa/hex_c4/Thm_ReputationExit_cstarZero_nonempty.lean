-- Prove2me | Theorems.hex_fa.hex_c4.Thm_ReputationExit_cstarZero_nonempty
-- name    : ReputationExit.cstarZero_nonempty
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:44:18.867518+00:00
-- url     : https://prove2.me/theorems/fac41af4-ee6a-595d-aa6f-d5e6a3886e9f
-- title:
--   Nonemptiness of $c^*(0)$ by compactness
-- statement:
--   This is the compactness argument that makes the commitment posture $c^*(0)$ of Theorem 2 well defined.
--
--   For a noise level $\varsigma > 0$, let $c^*(\varsigma) \subseteq [0, \bar c]$ be the set of lower Stackelberg actions of the $\varsigma$-game (the long-run player's optimal commitment postures). Let
--   $$c^*(0) = \limsup_{\varsigma \to 0} c^*(\varsigma)$$
--   be the set of all subsequential limits of selections: the points $c$ for which there are $\varsigma_n \to 0^+$ and $c_n \in c^*(\varsigma_n)$ with $c_n \to c$.
--
--   Suppose there is $\varsigma_0 > 0$ such that $c^*(\varsigma)$ is nonempty for every $\varsigma \in (0, \varsigma_0)$. Then:
--
--   1. $c^*(0)$ is nonempty;
--   2. $c^*(0) \subseteq [0, \bar c]$.
--
--   Every action set $c^*(\varsigma)$ lies in the compact interval $[0, \bar c]$. So a selection along $\varsigma_n = \varsigma_0/(n+2)$ has a convergent subsequence (Bolzano–Weierstrass), and the interval is closed. Theorem 2 fixes some $c^* \in c^*(0)$; this lemma shows such a choice exists whenever the commitment problems at small noise have solutions.
-- source:
--   Reputation in the Shadow of Exit (mission resource), Section 5.2, p. 21: "That c*(0) is nonempty follows from a compactness argument, noting c*(ς) is well-defined and nonempty for each ς and hence so must c*(0)"

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem cstarZero_nonempty (G : RegimeGame) (ς0 : ℝ) (hς0 : 0 < ς0)
    (hne : ∀ ς ∈ Ioo 0 ς0, (G.commitmentSet ς).Nonempty) :
    G.cstarZero.Nonempty ∧ G.cstarZero ⊆ Icc 0 G.cmax := by sorry
