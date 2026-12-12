-- Prove2me | Theorems.hex_fc.hex_0f.Thm_CardinalMatching_Binary_market_maps
-- name    : CardinalMatching.Binary.market_maps
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T01:25:25.578416+00:00
-- url     : https://prove2.me/theorems/fc0feff5-77f3-5a65-83ae-6dcdcbcbabf3
-- title:
--   Polynomial-time market expansion and contraction of rational allocations
-- statement:
--   There exist polynomial-time functions $f$ and $g$ on rational matrices implementing the following operations. Given a market $u$ of size $n\ge4$ with rational utilities in $[0,1]$, the matrix $f(u)$ encodes a valid EF+PO instance. There is an admissible modified market with original utilities $u$ and step
--   $$0<\varepsilon\le 1/(5n^5)$$
--   such that for every rational EF+PO answer $t$ on the expanded instance, there exists an EF+PO fractional perfect matching $x$ on this modified market with
--   $$
--   g(u,t)_{ij}=\frac{1}{k}\sum_{c,c'}x_{(i,c),(j,c')}.
--   $$
--   Here $k$ denotes the number of copies in the construction. The operations separate the combinatorial part of the reduction from the computation of supporting prices.
--
--   **Formalization Note** The statement allows any indexing of the modified agents and goods. The internal encodings are framed lists of rational rows, while validity and the answer relation use the external binary matrix code. The copy bound is the corrected one in the mission's admissibility predicate.
-- source:
--   Tröbst and Vazirani, https://arxiv.org/pdf/2402.08851v6, §2.2, Steps 1–5 (pp. 8–14), Theorems 8 and 24 (p. 14, proofs). Construction in Step 1 (p. 8) and the allocation part of Step 5 (p. 14), with the mission's corrected copy count and contraction normalization.

import Definitions.hex_78.hex_87.Def_CardinalMatching_Binary_Matrices
import Definitions.hex_56.hex_fe.Def_CardinalMatching_ModParams_xhat
import Definitions.hex_6a.hex_db.Def_CardinalMatching_EFPO

namespace CardinalMatching.Binary
open Turing.MultiTapeTM

theorem market_maps :
    ∃ (f : Mat → Mat) (g : Mat × Mat → Mat),
      ComputableInPolyTime f eMat eMat ∧ ComputableInPolyTime g (encPair eMat eMat) eMat ∧
      ∀ (n : ℕ) (u : Fin n → Fin n → ℚ), 4 ≤ n → (∀ i j, 0 ≤ u i j ∧ u i j ≤ 1) →
      ∃ P : ModParams n, P.u = (fun i j => (u i j : ℝ)) ∧ P.Admissible ∧
        P.ε ≤ 1/(5*(n:ℝ)^5) ∧ EFPO.valid (writeMat (f (matrix u))) ∧
        ∀ (m : ℕ) (t : Fin m → Fin m → ℚ),
          EFPO.answer (writeMat (f (matrix u))) (encRatMatrix m t) →
          ∃ x : P.Agent → P.Good → ℝ, IsEnvyFree P.util x ∧ IsParetoOptimal P.util x ∧
            IsFracPerfectMatching x ∧ ∃ y : Fin n → Fin n → ℚ,
              matrix y = g (matrix u, matrix t) ∧ (fun i j => (y i j : ℝ)) = P.xhat x := by sorry

end CardinalMatching.Binary
