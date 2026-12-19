-- Prove2me | Theorems.hex_db.hex_6b.Thm_cert246Data_packed_moment_pair_and_bound
-- name    : cert246Data.packed_moment_pair_and_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:18:59.989484+00:00
-- url     : https://prove2.me/theorems/db6bf67d-25d0-53c2-aca2-775edad6e434
-- title:
--   Exact packed reconstruction and a 256-bit bound for the dimension 49 moment fold
-- statement:
--   For each $0\leq s\leq t<272$, the $512$-bit field at the triangular index of $(s,t)$ equals the packed level reconstruction with dimension $50$, using $256$-bit lanes. The corresponding dimension $49$ fold over levels $0$ through $24$ is strictly less than $2^{256}$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/{BoundSound,BoundAssembly}.lean. Specialized to the hosted row checks. This theorem concerns the packed folds. Their identification with factorial moments is a further step.

import Definitions.hex_0c.hex_18.Def_PG246_MomentLevels
import Definitions.hex_c2.hex_bd.Def_PG246_PairTable
open cert246Data

theorem cert246Data.packed_moment_pair_and_bound (s t : ℕ) (ht : t < 272) (hs : s ≤ t) :
    treeAt 7 127 512 (2^512 - 1) pairT (triIdx s t) =
      nilMomentPairLevels 256 50 24 sigEnc nilLevelShifts nilLevelPmasks
        nilLevelWidths nilLevelMasks nilLevelTrees s t ∧
    nilMomentValueLevels 49 24 sigEnc nilLevelShifts nilLevelPmasks
      nilLevelWidths nilLevelMasks nilLevelTrees s t < 2 ^ 256 := by sorry
