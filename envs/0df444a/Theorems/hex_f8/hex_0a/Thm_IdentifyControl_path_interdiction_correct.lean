-- Prove2me | Theorems.hex_f8.hex_0a.Thm_IdentifyControl_path_interdiction_correct
-- name    : IdentifyControl.path_interdiction_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:03:52.648486+00:00
-- url     : https://prove2.me/theorems/f80aa598-800c-533f-9697-f10a7b74ea53
-- title:
--   Reduction of Theorem C.1: QSAT to Forbidden Pairs Path Interdiction
-- statement:
--   This is the reduction of Theorem C.1: 2-Quantified DNF-Satisfiability reduces to Forbidden Pairs $s$-$t$ Path Interdiction, with every arc on a path that avoids all forbidden pairs.
--
--   Let $\varphi$ be a DNF formula over variables $x_1, \dots, x_n$ and $y_1, \dots, y_m$. Let $\psi$ be its preprocessed form
--   $$
--   \psi = (\varphi \wedge \neg y_a \wedge \neg y_b) \vee (x_a \wedge y_a) \vee (x_b \wedge y_b),
--   $$
--   which has $n + 2$ $x$-variables. Let $(D, s, t, \mathcal F)$ be the Forbidden Pairs Path Interdiction instance built from $\psi$ in the proof of Theorem C.1, and let $\mathcal P_{\mathcal F}$ be the set of $s$-$t$-paths of $D$ containing no forbidden pair entirely. Then:
--
--   1. there is a set $S$ of at most $n + 2$ arcs of $D$ with
--   $$
--   P \cap S \neq \emptyset \quad \text{for every } P \in \mathcal P_{\mathcal F}
--   $$
--   if and only if $\exists x\, \forall y\, \varphi(x, y)$ holds;
--   2. every arc of $D$ lies on some path in $\mathcal P_{\mathcal F}$.
--
--   Part 1 is the equivalence proved for Theorem C.1, and part 2 is the restriction under which Theorem C.1 is stated. The preprocessing is needed for part 2: if $\varphi$ is a tautology, then in the instance built from $\varphi$ itself every valid path is one of the paths $Q_i$, and the clause arcs lie on no valid path.
--
--   **Formalization Note** The formula is a `DNF` (terms are lists of literals) and `pre φ` is $\psi$. The digraph is `Dψ (pre φ)` with nodes `.s` and `.t`. The forbidden pairs are the family `FpL (L1 (pre φ))` of the list `L1`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, proof of Theorem C.1, pp. 21-22 (PDF 22-23)

import Mathlib
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_63.hex_56.Def_IdentifyControl_ThreeCopies
import Definitions.hex_8c.hex_ee.Def_IdentifyControl_PathInterdiction
import Definitions.hex_9a.hex_38.Def_BudgetCoreExchange_QSAT2

set_option autoImplicit false

namespace IdentifyControl

open PathInterdiction ThreeCopies BudgetCoreExchange

theorem path_interdiction_correct (φ : DNF) :
    ((∃ S : Finset (AE (pre φ)), S.card ≤ (pre φ).n ∧
      ∀ P, (Dψ (pre φ)).IsValidPath .s .t (FpL (L1 (pre φ))) P → ∃ e ∈ P, e ∈ S) ↔ φ.QTrue) ∧
    ∀ a : AE (pre φ), ∃ P, (Dψ (pre φ)).IsValidPath .s .t (FpL (L1 (pre φ))) P ∧ a ∈ P := by sorry

end IdentifyControl
