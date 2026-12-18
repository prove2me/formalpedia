-- Prove2me | Theorems.hex_dc.hex_8c.Thm_MixedPB_greedy_outcome_feasible
-- name    : MixedPB.greedy_outcome_feasible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:17:23.302105+00:00
-- url     : https://prove2.me/theorems/dc8ce57f-ca6a-500d-a8b5-2e9f47607703
-- title:
--   Greedy stays within its budget
-- statement:
--   **Greedy respects its budget.**
--
--   Run Greedy (either the standard or the early-stopping variant, with any tie-breaking) with budget $B_G$, starting from a set $P_0$ with $c(P_0)\le B_G$. Every outcome $P^*$ satisfies
--   $$c(P^*)\le B_G\qquad\text{and}\qquad P_0\subseteq P^* .$$
--
--   Greedy only adds a project when it is affordable, i.e. when the cost of the current set plus the project's cost is at most $B_G$. So the selected set never exceeds the budget. In a mixed rule this guarantees that the pre-selected set $P_0$ handed to MES satisfies $c(P_0)\le B_G\le B_{\mathrm{MES}}$.
-- source:
--   arXiv:2606.23320v2, Section 2 (Greedy, PDF p. 3) and Section 3 (early-stopping variant, PDF p. 6)

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

/-- Greedy stays within its budget and only adds projects: if the starting set fits into
`B_G`, so does every Greedy outcome (either variant), and it contains the starting set. -/
theorem greedy_outcome_feasible {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (P₀ Pstar : Finset P)
    (h : IsGreedyOutcome I v B_G P₀ Pstar) (h0 : costSet I P₀ ≤ B_G) :
    costSet I Pstar ≤ B_G ∧ P₀ ⊆ Pstar := by sorry

end MixedPB
