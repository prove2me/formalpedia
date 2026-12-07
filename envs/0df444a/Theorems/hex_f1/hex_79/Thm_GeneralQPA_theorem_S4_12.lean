-- Prove2me | Theorems.hex_f1.hex_79.Thm_GeneralQPA_theorem_S4_12
-- name    : GeneralQPA.theorem_S4_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:57.050774+00:00
-- url     : https://prove2.me/theorems/f1794f80-dbcb-5a10-bde9-13ae2845d288
-- title:
--   Theorem S4.12 — intensive-output all-site asymptotics (Eq. (11))
-- statement:
--   Let $p$ be a nondegenerate sorted spectrum, $0<\epsilon<\min_{i<j}D_{i,j}$ and fix $m\ge1$. For all sufficiently large $n$, uniformly over sectors with $[\bar\varsigma]\in R_\epsilon$, the overhang removal irrep removes all $m$ boxes from row $k$ ($[\mu]=[\varsigma-me_k]$) and
--
--   $$ {}^kf^{[\varsigma][m]}_{[\mu],\mathrm{all}}=1-\sum_{i\ne k}\frac{m}{\Delta_{k,i}}\frac{p_i}{D_{k,i}}+O^{(n)}_{d,m,p,\epsilon}(n^{-2}).$$
--
--   Consequently the overall all-site utility of the overhang-removal protocol is
--
--   $$ {}^k\mathcal F_{\mathrm{all}}=1-\frac mn\sum_{i\ne k}\frac{p_i}{D_{k,i}^2}+o_{d,p,m}(n^{-1}).$$
--
--   Moreover, any valid environment that removes at least one box from an off-target row $\ell\ne k$ has sector-wise utility $O^{(n)}_{d,m,r,\epsilon}(n^{-1})$ on $R_\epsilon$.
--
--   Differences from the source:
--   - reading: 'If m ≥ 1 boxes are removed from an off-target row ℓ ≠ k, the contribution is O(n^{−1})' → every valid environment [λ] with λ_ℓ < ς_ℓ for some ℓ ≠ k has |kf_all| ≤ K/n on R_ϵ; reason: the proof covers removals from one off-target row and 'combinations of the cases above'
--   - reading: kF_all → the worst-case utility over the orbit (Eq. (S13a)); reason: U|k⟩⟨k|U† is ψ_k for nondegenerate p_k
--   - reading: the asymptotic standing assumptions → p sorted and strictly decreasing, 0 < ϵ < min_{i<j} D_{i,j}; reason: Eq. (35) and Section S6 A
--   - encoding: O^{(n)} / o-terms with subscripts → explicit ∃ K, N (resp. ∀ η ∃ N) quantifiers placed before the uniformly quantified variables; reason: Section S1 A
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Theorem S4.12, p. 25 (PDF 41)

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Theorem S4.12 (Intensive-output all-site asymptotics), PDF 41. For a nondegenerate sorted
spectrum, fixed `m ≥ 1` and `0 < ϵ < min D`: for all sufficiently large `n`, uniformly on `R_ϵ`,
the overhang irrep removes all `m` boxes from row `k` and
`kf^{[ς] [m]}_{[µ], all} = 1 − Σ_{i≠k} (m/∆_{k,i}) p_i/D_{k,i} + O^{(n)}_{d,m,p,ϵ}(n^{−2})` (Eq. (S141));
consequently `kF_all = 1 − (m/n) Σ_{i≠k} p_i/D_{k,i}² + o_{d,p,m}(n^{−1})` (Eq. (S142)); and a valid
environment removing at least one box from an off-target row contributes `O^{(n)}_{d,m,r,ϵ}(n^{−1})`. -/
theorem theorem_S4_12 {d : ℕ} (p : Fin d → ℝ) (hp : IsNondegSpectrum p) (k : Fin d) (ϵ : ℝ)
    (hϵ : IsAdmissibleEps p ϵ) (m : ℕ) (hm : 1 ≤ m) :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ ς ∈ partitionsOf d n, normalized ς n ∈ typicalRegion p ϵ →
      overhangRemoval ς k m = (fun i => ς i - (m : ℤ) * unitVec k i) ∧
      |sectorUtilityAll ς (overhangRemoval ς k m) m k p -
          (1 - ∑ i ∈ Finset.univ.erase k, ((m : ℝ) / (gap ς k i : ℝ)) * (p i / specGap p k i))| ≤
        K / (n : ℝ) ^ 2) ∧
    (∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
      |worstAllSite k n m p (overhangProtocol d k n m) -
          (1 - ((m : ℝ) / n) * ∑ i ∈ Finset.univ.erase k, p i / specGap p k i ^ 2)| ≤ η / n) ∧
    (∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ ς ∈ partitionsOf d n, normalized ς n ∈ typicalRegion p ϵ →
      ∀ lam : YD d, IsValidEnv ς lam m → (∃ ℓ, ℓ ≠ k ∧ lam ℓ < ς ℓ) →
        |sectorUtilityAll ς lam m k p| ≤ K / n) := by sorry

end GeneralQPA
