-- Prove2me | Theorems.hex_fa.hex_24.Thm_BatchMaxService_Metric_parent_certificate_isTree
-- name    : BatchMaxService.Metric.parent_certificate_isTree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:02:57.270482+00:00
-- url     : https://prove2.me/theorems/fa24a6a4-b336-5b5a-9324-875cc6d837f2
-- title:
--   Parent-pointer certificate for finite trees
-- statement:
--   Let $V\subseteq X$ be a finite vertex set containing a root $r$, and let $E$ be a set of unordered pairs of sites. Suppose there are a rank function $\mathrm{rk}:X\to\mathbb N$ and a parent map $\pi:X\to X$ such that
--
--   1. every $y\in V\setminus\{r\}$ has $\pi(y)\in V$, $\mathrm{rk}(\pi(y))<\mathrm{rk}(y)$ and $\{\pi(y),y\}\in E$;
--   2. every edge of $E$ is of the form $\{\pi(y),y\}$ for some $y\in V\setminus\{r\}$.
--
--   Then $(V,E)$ is a tree in the sense of the platform's metric-tree predicate: $V$ is nonempty, every edge has both ends in $V$, and the spanning subgraph is connected and has no circuit.
--
--   This certificate covers every tree that is grown by repeatedly attaching a new leaf to an existing vertex: Prim's algorithm, a tree extracted from a walk, and a spanning path.
-- source:
--   Lu, Ren, Liu, Tang, Online Service with Per-Batch Maximum Delays, STOC 2027 submission #218, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/218.pdf, Section 3.3 (printed p. 6) and Section 5.3 (printed pp. 17-18): trees grown by leaf attachment (Steiner trees from walks, Prim trees, spanning paths)

import Mathlib
import Definitions.hex_7f.hex_15.Def_BatchMaxService_Metric_Trees

namespace BatchMaxService.Metric

/-- A finite edge set given by parent pointers that strictly decrease a rank function
    forms a tree on its vertex set. -/
theorem parent_certificate_isTree {n : ℕ} (V : Finset (Fin n)) (E : Finset (Sym2 (Fin n)))
    (root : Fin n) (hroot : root ∈ V) (rank : Fin n → ℕ) (par : Fin n → Fin n)
    (hpar : ∀ y ∈ V, y ≠ root → par y ∈ V ∧ rank (par y) < rank y ∧ s(par y, y) ∈ E)
    (hE : ∀ e ∈ E, ∃ y ∈ V, y ≠ root ∧ e = s(par y, y)) :
    IsTree (⟨V, E⟩ : MetricTree n) := by sorry

end BatchMaxService.Metric
