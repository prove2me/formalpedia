-- Prove2me | Theorems.hex_fb.hex_04.Thm_PriceCapacities_UpperBound_Support_lemma_4_2
-- name    : PriceCapacities.UpperBound.Support.lemma_4_2
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-27T23:32:43.468991+00:00
-- url     : https://prove2.me/theorems/fb04f664-00b2-4c7b-b94f-8d4ca86ed048
-- title:
--   Lemma 4.2 — decomposition into balanced pairs
-- statement:
--   Let $C$ be a nonnegative finitely supported weighted set with mass $M>0$, and let $r$ assign a real cost to each point. There are finitely many unit-mass weighted sets $B_j$, each supported on at most two points of $C$ and each of mean cost $C(r)/M$, and weights $t_j\geq0$ such that $$\sum_j t_j=M,\qquad\sum_j(t_j/M)B_j=C/M.$$ Sampling a balanced pair proportionally to its weight therefore preserves the cluster in expectation.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets. https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/1308e6ff34ce68bed31fb12f40828344a314a5c5/CapacitatedCoresetsUpperBounds/Sampling.lean#L197

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
open CapCoreset

namespace PriceCapacities.UpperBound.Support

theorem lemma_4_2 {X : Type*} (C : WSet X) (hC : IsNonneg C) (hn : 0 < mass C) (r : X → ℝ) :
    ∃ (L : ℕ) (t : Fin L → ℝ) (B : Fin L → WSet X),
      (∀ s, 0 ≤ t s) ∧ (∀ s, IsBalancedPair C r (wsum C r / mass C) (B s)) ∧
        ∑ s, t s = mass C ∧ ∑ s, (t s / mass C) • B s = (mass C)⁻¹ • C := by sorry

end PriceCapacities.UpperBound.Support
