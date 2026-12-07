-- Prove2me | Theorems.hex_e5.hex_8f.Thm_ErdosHajnal_bull_narrow
-- name    : ErdosHajnal.bull_narrow
-- status  : Proved
-- author  : @pets
-- created : 2026-12-07T01:13:50.264987+00:00
-- url     : https://prove2.me/theorems/e58f9b37-83e9-518c-ac47-25e822cd4c2d
-- title:
--   Chudnovsky–Safra Theorem 1.3: finite bull-free graphs are narrow
-- statement:
--   A finite bull-free graph is narrow. Concretely, give each vertex a nonnegative real weight, such that every subset inducing a perfect graph has total weight at most one. Then the sum over all vertices of the squared weights is at most one. Perfect means every induced subgraph is colorable with its clique number.
-- source:
--   M. Chudnovsky and S. Safra, The Erdős–Hajnal conjecture for bull-free graphs, JCTB 98 (2008), 1301–1310, Theorem 1.3. https://web.math.princeton.edu/~mchudnov/EHbullfree.pdf

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_ba.hex_60.Def_ErdosHajnal_bullGraph

open SimpleGraph
open scoped BigOperators

namespace ErdosHajnal

/-- Chudnovsky–Safra Theorem 1.3, with narrowness written out. -/
theorem bull_narrow {V : Type} [Fintype V] (G : SimpleGraph V) (hfree : ¬ bullGraph ⊴ G) :
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
      (∀ s : Finset V,
        (∀ t : Set (↑s : Set V),
          ((G.induce (↑s : Set V)).induce t).Colorable
            ((G.induce (↑s : Set V)).induce t).cliqueNum) →
        ∑ v ∈ s, w v ≤ 1) →
      ∑ v : V, (w v)^2 ≤ 1 := by
  sorry

end ErdosHajnal
