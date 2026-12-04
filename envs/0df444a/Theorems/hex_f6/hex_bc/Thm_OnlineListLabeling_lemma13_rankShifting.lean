-- Prove2me | Theorems.hex_f6.hex_bc.Thm_OnlineListLabeling_lemma13_rankShifting
-- name    : OnlineListLabeling.lemma13_rankShifting
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T19:37:11.990771+00:00
-- url     : https://prove2.me/theorems/f6bc2412-59fa-5e77-8c5e-3686acff4355
-- title:
--   Lemma 13 — uniform dummy shift bounds every rank
-- statement:
--   Let $A$ be an insertion/deletion-symmetric history-independent scheme. Its shifted scheme uses $2m$ virtual slots, $m$ padding elements, and a uniform offset in $\{0,\ldots,m\}$. For each real rank, its expected cost is at most a constant times $(m+1)^{-1}$ times the sum of virtual expected costs over all legal ranks of the corresponding edit. Unused terms up to $2m$ contribute zero.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 13, Lemma 13. https://arxiv.org/pdf/2203.02763v3#page=14

import Definitions.hex_82.hex_e1.Def_OnlineListLabeling_ZenoEmbedding

namespace OnlineListLabeling

theorem lemma13_rankShifting :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m ceiling : ℕ) (A : HistoryIndependent (2 * m) (m + ceiling)), A.symmetric →
        ∃ B : HistoryIndependent m ceiling, B.symmetric ∧
          (∀ n h r, (B.insertion n h r).joint.map toRawPair = shiftedLawOf A h r) ∧
          ∀ (n : ℕ) (h : n + 1 ≤ ceiling) (r : Fin (n + 1)),
            B.deleteCost h r ≤ C *
              (∑ j : Fin (m + n + 1), A.deleteCost (n := m + n) (by omega) j) / (m + 1) := by sorry

end OnlineListLabeling
