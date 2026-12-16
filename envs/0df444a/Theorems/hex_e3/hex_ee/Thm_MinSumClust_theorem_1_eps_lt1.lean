-- Prove2me | Theorems.hex_e3.hex_ee.Thm_MinSumClust_theorem_1_eps_lt1
-- name    : MinSumClust.theorem_1_eps_lt1
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-15T23:58:42.760737+00:00
-- url     : https://prove2.me/theorems/e3eeeb7c-4216-5dff-861a-87b221a36090
-- title:
--   Theorem 1: epsilon < 1 branch
-- statement:
--   Theorem 1 for approximation parameter $0 < \varepsilon < 1$: there are a
--   polynomial $p$ and a polynomial-time machine producing feasible $k$-clusterings
--   for every coin string, with expected cost at most $(2.16\cdot10^9+\varepsilon)
--   \cdot \mathrm{opt}$.
-- source:
--   Anand et al., *A Constant Approximation for Min-sum k-Clustering*, Theorem 1, p.1 (PDF p.3); case split on epsilon >= 1 vs epsilon < 1.

import Mathlib
import Definitions.hex_10.hex_1d.Def_OnlineCRS_Combine_Sym
import Definitions.hex_06.hex_1f.Def_MinSumClust_Inst
import Definitions.hex_9f.hex_e6.Def_MinSumClust_opt
import Definitions.hex_f3.hex_7e.Def_MinSumClust_encInst
import Definitions.hex_ff.hex_5b.Def_MinSumClust_coinAvg

namespace MinSumClust

theorem theorem_1_eps_lt1 (ε : ℝ) (hε : 0 < ε) (h1 : ε < 1) :
    ∃ (p : Polynomial ℕ) (alg : Inst × List Bool → List ℕ),
      Nonempty (Turing.TM2ComputableInPolyTime encInstCoins encLabels alg) ∧
      ∀ I : Inst, I.WellFormed →
        (∀ w : List Bool, w.length = p.eval (encInst I).length →
            IsKClustering I (alg (I, w))) ∧
          coinAvg I p (fun w => labelCost I (alg (I, w))) ≤ (2160000000 + ε) * opt I := by
  sorry

end MinSumClust
