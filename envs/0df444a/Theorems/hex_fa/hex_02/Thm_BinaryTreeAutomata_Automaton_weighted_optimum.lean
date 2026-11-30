-- Prove2me | Theorems.hex_fa.hex_02.Thm_BinaryTreeAutomata_Automaton_weighted_optimum
-- name    : BinaryTreeAutomata.Automaton.weighted_optimum
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T07:22:34.031509+00:00
-- url     : https://prove2.me/theorems/fa0235f4-7be4-48e5-adde-6bd40f4453aa
-- title:
--   A finite tree-automaton dynamic program returns the optimum signed cost and its exact multiplicity
-- statement:
--   Give each Boolean leaf choice an integer primary cost and a natural secondary key, both additive across disjoint subtrees. If $c$ is the attained minimum cost of an accepted marking, the materialized dynamic program returns $c$, the exact number of accepted markings of cost $c$, and the largest secondary key among them.
-- source:
--   Chakraborty, Ordyniak and Siebertz, Model Checking for Metric Extensions of Monadic Second-Order Logic, arXiv:2610.41974, Definition 2.7 and Theorem 2.8, pp. 16-17. Auxiliary bit-complexity lemma.

import Mathlib
import Definitions.hex_73.hex_a6.Def_BinaryTreeAutomata_WeightedMarkings
import Definitions.hex_f1.hex_1f.Def_BinaryTreeAutomata_Optimum
open BinaryTreeAutomata

namespace BinaryTreeAutomata.Automaton

theorem weighted_optimum {L B : Type} (A : Automaton (L × Bool) B)
    (w : L → Bool → ℤ × ℕ) (t : Term L B) (c : ℤ)
    (lower : ∀ z : t.Marking, A.accept (A.eval (t.marked z)) = true → c ≤ (t.scores w z).1)
    (hit : ∃ z : t.Marking, A.accept (A.eval (t.marked z)) = true ∧ (t.scores w z).1 = c) :
    let best := Finset.univ.filter (fun z : t.Marking =>
      A.accept (A.eval (t.marked z)) = true ∧ (t.scores w z).1 = c)
    A.weightedTotal (fun a b => Optimum.value (w a b).1 1 (w a b).2) t =
      Optimum.value c best.card (best.sup fun z => (t.scores w z).2) := by sorry

end BinaryTreeAutomata.Automaton
