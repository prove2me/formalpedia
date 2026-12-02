-- Prove2me | Theorems.hex_fc.hex_e6.Thm_CityCBC_collision
-- name    : CityCBC.collision
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:50:53.971387+00:00
-- url     : https://prove2.me/theorems/fce69ff7-3001-5601-83ea-0e2cf680c3c7
-- title:
--   No collisions in the CBC trie
-- statement:
--   Let $S$ be a finite set of block lists over a finite abelian group $G$ and let $V$ be its set of nodes, the nonempty prefixes of members of $S$. For a uniformly random function $\rho : G \to G$, the probability that two distinct nodes $u \ne v$ of $V$ call $\rho$ on the same input, $\mathrm{cbcIn}_\rho(u) = \mathrm{cbcIn}_\rho(v)$ where $\mathrm{cbcIn}_\rho(u'\,\|\,x) = \mathrm{cbc}_\rho(u') + x$, is at most $\frac{|V|(|V|-1)}{2|G|}$.
-- source:
--   Bellare–Kilian–Rogaway 2000 (https://doi.org/10.1006/jcss.1999.1694); Petrank–Rackoff 2000 (https://doi.org/10.1007/s001450010009)

import Mathlib
import Definitions.hex_9a.hex_8b.Def_CityCBC

open CityCBC

/-- **Core lemma (no collisions in the CBC trie).** Let `V = nodes S` be the nonempty
prefixes of a finite set `S` of block lists. For a uniformly random function
`ρ : G → G`, the probability that two distinct nodes `u ≠ v` of `V` call `ρ` on the same
input, `cbcIn ρ u = cbcIn ρ v`, is at most `|V| (|V| - 1) / (2 |G|)`. -/
theorem CityCBC.collision {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset (List G)) :
    prob (fun ρ : G → G => ∃ u ∈ nodes S, ∃ v ∈ nodes S, u ≠ v ∧ cbcIn ρ u = cbcIn ρ v)
      ≤ ((nodes S).card : ℝ) * ((nodes S).card - 1) / (2 * Fintype.card G) := by
  sorry
