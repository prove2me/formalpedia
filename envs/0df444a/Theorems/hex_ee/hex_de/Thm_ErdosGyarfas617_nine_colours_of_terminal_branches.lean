-- Prove2me | Theorems.hex_ee.hex_de.Thm_ErdosGyarfas617_nine_colours_of_terminal_branches
-- name    : ErdosGyarfas617.nine_colours_of_terminal_branches
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T20:46:20.648088+00:00
-- url     : https://prove2.me/theorems/eede293a-9c0a-5548-a8c5-f9ac7eb5b1ad
-- title:
--   Erdős Problem 617 for $r = 9$, assuming the computer-checked branches of Sneiderman's 26- and 27-vertex terminals
-- statement:
--   **Erdős Problem 617, the case $r = 9$, conditional on two finite claims.**
--
--   **The family.** Call a graph $H$ on a vertex set $W$ *admissible* if it satisfies all four of the following:
--
--   - $\alpha(H) \le 3$ and $\omega(H) \le 8$;
--   - every $10$ vertices span at most $37$ edges;
--   - every vertex subset $S$ satisfies the density condition
--   $$e(H[S]) + 8\,p_9(|S|) \le \binom{|S|}{2}.$$
--
--   Here $p_9(n) = 9\binom{q}{2} + qb$ for $n = 9q + b$ with $0 \le b < 9$. This is the Turán number: the fewest edges an $n$-vertex graph with independence number at most $9$ can have.
--
--   In a hypothetical counterexample colouring, the graph of the target colour on any vertex set satisfies these conditions. The density condition holds because the eight other colours each have independence number at most $9$.
--
--   **The finite claims.**
--
--   - $H_{26}$: no admissible graph on $26$ vertices has minimum degree at least $8$ and at most $120$ edges.
--   - $H_{27}$: no admissible graph on $27$ vertices has minimum degree at least $9$.
--
--   These are the branches of R. Sneiderman's terminal results $P_3(26) \ge 121$ and $\mathcal P_3(27) = \varnothing$ that he settles by computer. His computations use only the conditions above.
--
--   **The conclusion.** Assume $H_{26}$ and $H_{27}$. Then every colouring
--   $$\chi : \binom{[82]}{2} \to \{0,1,\dots,8\}$$
--   of the edges of $K_{82}$ with nine colours has a set $S$ of $10$ vertices and a colour $c$ such that no edge inside $S$ has colour $c$.
--
--   Here $82 = r^2 + 1$ and $10 = r + 1$ with $r = 9$. Erdős Problem 617 asks whether this holds for every $r \ge 3$.
--
--   **Formalization note.** Edge counts are written as numbers of ordered adjacent pairs, so they are twice the edge counts above:
--
--   - the bound for $10$-sets is $74 = 2 \cdot 37$;
--   - the edge bound in $H_{26}$ is $240 = 2 \cdot 120$;
--   - the Turán term $9q(q-1) + 2qb$ is $2p_9(n)$, and $|S|(|S|-1)$ is $2\binom{|S|}{2}$.
--
--   The colouring is defined on `Sym2 (Fin 82)`, and only pairs of distinct vertices are constrained.
-- source:
--   Erdős Problem 617, https://www.erdosproblems.com/617 ; R. Sneiderman, Erdős Problem 617 fixed cases (2026), r9 paper: Theorem thm:o26 (degree-8 and degree-9 branches), Theorem thm:o27 (Lemma two-row (ii) and Proposition d10), https://github.com/Robby955/erdos-617-fixed-cases/tree/main/r9 ; Lean formalisation: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/Problem617

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Prod

theorem ErdosGyarfas617.nine_colours_of_terminal_branches
    (H26m : (∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V),
      W.card = 26 →
      (∀ s ⊆ W, G.IsIndepSet (s : Set V) → s.card ≤ 3) →
      (∀ s ⊆ W, G.IsClique (s : Set V) → s.card ≤ 8) →
      (∀ s ⊆ W, s.card = 10 → ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2)).card ≤ 74) →
      (∀ s ⊆ W, ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2)).card +
        8 * (9 * (s.card / 9) * (s.card / 9 - 1) + 2 * (s.card / 9) * (s.card % 9)) ≤
          s.card * (s.card - 1)) →
      (∀ x ∈ W, 8 ≤ (W.filter (G.Adj x)).card) → ((W ×ˢ W).filter (fun p => G.Adj p.1 p.2)).card ≤ 240 → False))
    (H27m : (∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V),
      W.card = 27 →
      (∀ s ⊆ W, G.IsIndepSet (s : Set V) → s.card ≤ 3) →
      (∀ s ⊆ W, G.IsClique (s : Set V) → s.card ≤ 8) →
      (∀ s ⊆ W, s.card = 10 → ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2)).card ≤ 74) →
      (∀ s ⊆ W, ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2)).card +
        8 * (9 * (s.card / 9) * (s.card / 9 - 1) + 2 * (s.card / 9) * (s.card % 9)) ≤
          s.card * (s.card - 1)) →
      (∀ x ∈ W, 9 ≤ (W.filter (G.Adj x)).card) → False)) :
    ∀ χ : Sym2 (Fin 82) → Fin 9, ∃ S : Finset (Fin 82), S.card = 10 ∧
      ∃ c : Fin 9, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ s(x, y) ≠ c := by sorry
