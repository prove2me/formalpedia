-- Prove2me | Theorems.hex_f1.hex_5d.Thm_CVQKD_Gaussian_sector_sum_le_Bnk
-- name    : CVQKD.Gaussian.sector_sum_le_Bnk
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:56.73356+00:00
-- url     : https://prove2.me/theorems/f15d7ba2-5ecb-55dd-818c-e7f02161fbfa
-- title:
--   sector sum le Bnk (Gaussian.SectorEnvelope)
-- statement:
--   In the `CVQKD.Gaussian.SectorEnvelope` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Gaussian.sector_sum_le_Bnk`) establishes the following result: The `k+1` actual terms can be bounded by `K+1` copies of the maximal coefficient and survival, without introducing a sector dimension.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 2 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Gaussian.sector_sum_le_Bnk` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Gaussian.sector_sum_le_Bnk {n k K : ℕ} (hn : 4 ≤ n) (hk : k ≤ K) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : (∑ j ∈ Finset.range (k + 1), sectorWeight n j (k - j) * betaSurvival n j η) ≤ Bnk n K * betaSurvival n K η`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Gaussian/SectorEnvelope.lean#L47-L73

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial
import Definitions.hex_4b.hex_5f.Def_CVQKD_Gaussian_SectorEnvelope

noncomputable section
open scoped BigOperators
open CVQKD
open CVQKD.Gaussian

theorem CVQKD.Gaussian.sector_sum_le_Bnk {n k K : ℕ} (hn : 4 ≤ n) (hk : k ≤ K) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (∑ j ∈ Finset.range (k + 1), sectorWeight n j (k - j) * betaSurvival n j η) ≤
      Bnk n K * betaSurvival n K η := by sorry
