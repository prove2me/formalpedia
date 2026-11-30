-- Prove2me | Theorems.hex_aa.hex_2f.Thm_Erdos180_degree_eq_natCard_neighborSet
-- name    : Erdos180.degree_eq_natCard_neighborSet
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-08-04T01:58:30.567503+00:00
-- url     : https://prove2.me/theorems/aa2f5266-f525-4b8a-b533-c3de925a98c2
-- title:
--   Degree as a cardinal
-- statement:
--   For a vertex $v$ of a simple graph $G$ with finite neighbourhood,
--
--   $$\deg_G(v) \;=\; \#\, N_G(v).$$
--
--   The companion of the previous identity, used wherever the minimum-degree hypothesis
--   $\delta(B) \ge d$ of Lemma 3.2 is transported between formulations.
-- source:
--   https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L56-L60

import Definitions.hex_0e.hex_31.Def_erdos180_core4
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.SetTheory.Cardinal.Finite

open Erdos180
open Finset SimpleGraph
open scoped Classical

theorem Erdos180.degree_eq_natCard_neighborSet {V : Type*}
    (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    G.degree v = Nat.card (G.neighborSet v) := by sorry
