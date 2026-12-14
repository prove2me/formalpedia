-- Prove2me | Theorems.hex_ee.hex_20.Thm_ErdosGyarfas617_eight_colours_of_degree_eight_branch
-- name    : ErdosGyarfas617.eight_colours_of_degree_eight_branch
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T20:26:30.63647+00:00
-- url     : https://prove2.me/theorems/ee2099fd-84cb-5873-a9c0-b10b8b5e1d78
-- title:
--   Erdős Problem 617 for $r = 8$, assuming the degree-8 branch of Sneiderman's 24-vertex floor
-- statement:
--   **Erdős Problem 617, the case $r = 8$, conditional on one finite claim.**
--
--   *The finite claim (hypothesis $H$).* Let $H$ be a graph on a set $W$ of $24$ vertices with the following properties:
--
--   - independence number $\alpha(H) \le 3$;
--   - clique number $\omega(H) \le 7$;
--   - every $9$ vertices span at most $29$ edges;
--   - minimum degree at least $8$;
--   - at most $105$ edges in total.
--
--   $H$ asserts that no such graph exists. This is the minimum-degree-eight branch of R. Sneiderman's 24-vertex floor $P_3(24) \ge 106$. Sneiderman settles it by computer, reducing it to $861$ SAT instances refuted by checked LRAT proofs.
--
--   *The conclusion.* Assuming $H$: for every colouring
--   $$\chi : \binom{[65]}{2} \to \{0,1,\dots,7\}$$
--   of the edges of $K_{65}$ with eight colours, there are a set $S$ of $9$ vertices and a colour $c$ such that no edge inside $S$ has colour $c$.
--
--   Here $65 = r^2+1$ and $9 = r+1$ with $r = 8$. Erdős Problem 617 asks whether this holds for every $r \ge 3$.
--
--   *Reading the Lean statement.* Edge counts in the hypothesis are written as numbers of ordered adjacent pairs, so they are twice the edge counts above:
--
--   - the bound for $9$-sets is $58 = 2 \cdot 29$;
--   - the total bound is $210 = 2 \cdot 105$.
--
--   The degree of $x$ is the number of neighbours of $x$ in $W$. The hypothesis is quantified over all vertex types and all $24$-vertex subsets, which is equivalent to quantifying over graphs on $24$ vertices.
--
--   In the conclusion, an edge is an unordered pair `Sym2 (Fin 65)`. The colouring is also defined on the diagonal, but only pairs of distinct vertices are constrained.
-- source:
--   Erdős Problem 617, https://www.erdosproblems.com/617 ; R. Sneiderman, Erdős Problem 617 fixed cases (2026), r7-r8 paper, Theorem thm:r8, the d = 8 branch of the proof of P_3(24) >= 106 (eq. r8-p324), https://github.com/Robby955/erdos-617-fixed-cases/tree/main/r7-r8 ; Lean formalisation: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/Problem617

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Prod

theorem ErdosGyarfas617.eight_colours_of_degree_eight_branch
    (H : ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V),
      W.card = 24 →
      (∀ s ⊆ W, G.IsIndepSet (s : Set V) → s.card ≤ 3) →
      (∀ s ⊆ W, G.IsClique (s : Set V) → s.card ≤ 7) →
      (∀ s ⊆ W, s.card = 9 → ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2)).card ≤ 58) →
      (∀ x ∈ W, 8 ≤ (W.filter (G.Adj x)).card) →
      ((W ×ˢ W).filter (fun p => G.Adj p.1 p.2)).card ≤ 210 → False) :
    ∀ χ : Sym2 (Fin 65) → Fin 8, ∃ S : Finset (Fin 65), S.card = 9 ∧
      ∃ c : Fin 8, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ s(x, y) ≠ c := by sorry
