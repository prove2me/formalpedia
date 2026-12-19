-- Prove2me | Theorems.hex_fa.hex_f5.Thm_MixedPB_greedy_cc_multiwinner_pjr_fails_by_factor_k
-- name    : MixedPB.greedy_cc_multiwinner_pjr_fails_by_factor_k
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:35:38.011621+00:00
-- url     : https://prove2.me/theorems/faf5fb97-7820-5c1e-bc18-dbe9f410124d
-- title:
--   GreedyCC gives a group deserving $k$ seats only one (multiwinner)
-- statement:
--   In multiwinner instances, GreedyCC can give a cohesive group that deserves $k$ projects only a single approved project. In particular it fails PJR for every committee size $k\ge2$.
--
--   For every integer $k\ge1$ there is a multiwinner instance (all project costs $1$, budget $B=k$) on which GreedyCC (with no pre-selected projects) has an outcome, and every GreedyCC outcome $Q$ has a voter group $N'$ with the following properties:
--
--   1. $N'$ deserves $\ell=k$ projects under PJR: $|N'|\ge k\cdot\frac nB$;
--   2. $N'$ jointly approves at least $k$ common projects: $\bigl|\bigcap_{i\in N'}A_i\bigr|\ge k$;
--   3. yet exactly one selected project is approved by a member of the group:
--   $$
--   \Bigl|\,Q\cap\bigcup_{i\in N'}A_i\,\Bigr| = 1 .
--   $$
--
--   The witness has a single voter who approves all $k$ projects. GreedyCC selects one of them and then stops, because every voter is represented. PJR would require all $k$.
--
--   This complements the positive [JR guarantee of GreedyCC](p2m:theorem/f1531b94-9c54-5adb-a1f3-69335246bdd5) and contrasts with the [PJR guarantee of Sequential Phragmén](p2m:theorem/dcfd9baf-e98b-51af-9796-a43d3fa1532f) in the multiwinner setting (Section 7.1). It is the multiwinner face of [GreedyCC failing α-PJR+ for every α](p2m:theorem/9f349cf9-3b8d-5908-8cc0-b88fc1579b9d), and illustrates the Section 6.4 remark that GreedyCC does not prioritize projects that a voter approves beyond the first.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (GreedyCC stops once all voters are represented), Section 6.4 remark (GreedyCC does not prioritize projects approved beyond the first) and Section 7.1 (multiwinner); PJR as in Sanchez-Fernandez et al. 2017

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_multiwinner_pjr_fails_by_factor_k (k : ℕ) (hk : 1 ≤ k) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∀ p, I.cost p = 1) ∧ I.budget = k ∧
      (∃ Q, IsGreedyCCOutcome I I.budget ∅ Q) ∧
      ∀ Q, IsGreedyCCOutcome I I.budget ∅ Q →
        ∃ N' : Finset (Fin n),
          (k : ℝ) * n ≤ N'.card * I.budget ∧ k ≤ (commonApproved I N').card ∧
          (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i).card = 1 := by sorry

end MixedPB
