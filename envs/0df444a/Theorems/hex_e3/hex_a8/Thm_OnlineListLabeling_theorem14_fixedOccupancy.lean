-- Prove2me | Theorems.hex_e3.hex_a8.Thm_OnlineListLabeling_theorem14_fixedOccupancy
-- name    : OnlineListLabeling.theorem14_fixedOccupancy
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T23:47:40.782934+00:00
-- url     : https://prove2.me/theorems/e3a8f731-210d-5f1d-9f55-b1972a36dbed
-- title:
--   Theorem 14 (fixed ambient occupancy)
-- statement:
--   Let $m$ be the fixed array length and let $0<\varepsilon<1$. Set $d=\lfloor m/(1+\varepsilon)\rfloor$. There exists a history-independent, insertion/deletion-symmetric list-labeling policy for occupancies $0,\ldots,d$ for which every legal insertion or deletion, at any fixed rank, has expected cost at most
--   $$
--   \frac{C}{\varepsilon}(\log_2 m)^{3/2}
--   $$
--   for an absolute constant $C$. The cost is one plus the number of surviving items that change slots.
--
--   The policy realizes the fixed-occupancy shifted Zeno law. It uses $2m$ ambient slots, keeps exactly $K=m+d$ ambient items at each real endpoint, and exchanges a real item for the first upper dummy at each real edit. Both legs through the $(K-1)$-item intermediate use the same reference count $K$ and ambient slack parameter $\eta=\varepsilon/(2+\varepsilon)$. One uniform shift and shared item priorities specify the ordered endpoint law.
-- source:
--   Correction to Bender et al., https://arxiv.org/pdf/2203.02763#page=15 (Theorem 14), using Lemma 6 on PDF page 11.

import Definitions.hex_f7.hex_96.Def_OnlineListLabeling_FixedOccupancyZeno

namespace OnlineListLabeling

theorem theorem14_fixedOccupancy :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
        ∃ A : HistoryIndependent m (denseCeiling m ε), A.symmetric ∧
          Realizes A (fun n r => fixedShiftZenoLaw m (denseCeiling m ε) n (ε / (2 + ε)) r) ∧
          ∀ (n : ℕ) (h : n + 1 ≤ denseCeiling m ε) (r : Fin (n + 1)),
            A.insertCost h r ≤ C / ε * logThreeHalves m ∧
            A.deleteCost h r ≤ C / ε * logThreeHalves m := by sorry

end OnlineListLabeling
