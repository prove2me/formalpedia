-- Prove2me | Theorems.hex_17.hex_b6.Thm_mme_CW_coupled_raw_cyclic_value_of_ratio
-- name    : mme_CW_coupled_raw_cyclic_value_of_ratio
-- status  : Open
-- author  : @marwahaha
-- created : 2026-08-24T04:30:46.717735+00:00
-- url     : https://prove2.me/theorems/17b64944-2118-46d6-80a7-32bd3587dece
-- title:
--   Raw cyclic value from the coupled CW pruning condition
-- statement:
--   Let $D_q$ be the explicit four-sum coupled constituent and suppose the optimized block ratio $G/L=q^{3\tau}/2$ exceeds the paper's pruning threshold $3.41$. The Salem--Spencer hashing, collision elimination, and asymptotic block count on journal pp. 270--272 give the cyclic symmetrization the raw tau-value
--
--   $$
--   4q^{3\tau}(q^{3\tau}+2).
--   $$
--
--   The conclusion retains actual restrictions of arbitrarily large tensor powers to finite direct sums of concrete matrix-multiplication tensors.
-- source:
--   D. Coppersmith and S. Winograd, Matrix Multiplication via Arithmetic Progressions, Journal of Symbolic Computation 9 (1990), lemma and proof on journal pp. 270--272 (PDF pp. 20--22); https://www.sciencedirect.com/science/article/pii/S0747717108800132

import Definitions.hex_c0.hex_bc.Def_mme_CW_coupled_value
open MME
universe u

theorem mme_CW_coupled_raw_cyclic_value_of_ratio
    {K : Type u} [Field K]
    (q : ℕ) (hq : 3 ≤ q) (tau : ℝ) (htau : 2 ≤ 3 * tau)
    (hratio : (341 : ℝ) / 100 < (q : ℝ) ^ (3 * tau) / 2) :
    HasTauValueAtLeast (cyclicSymmetrization (coupledObj K q)) tau
      (4 * (q : ℝ) ^ (3 * tau) * ((q : ℝ) ^ (3 * tau) + 2)) := by sorry
