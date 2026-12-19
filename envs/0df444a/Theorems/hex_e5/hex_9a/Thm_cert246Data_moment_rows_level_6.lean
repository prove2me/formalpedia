-- Prove2me | Theorems.hex_e5.hex_9a.Thm_cert246Data_moment_rows_level_6
-- name    : cert246Data.moment_rows_level_6
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:14:29.795861+00:00
-- url     : https://prove2.me/theorems/e59a903f-47c9-52c2-a90d-60272fc55072
-- title:
--   Active moment recurrence at level 6 for all 272 signature rows
-- statement:
--   For each signature row $0\leq t<272$, the active entries of the level 6 moment table pass the recurrence check against the level 5 table. The starting offset of the row is $t(t+1)/2$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Checks/Workers and Kernel/Moments.lean. Individual row proofs grouped into one theorem.

import Definitions.hex_1e.hex_6c.Def_PG246_Level5Data
import Definitions.hex_4b.hex_d2.Def_PG246_Level6Data
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem cert246Data.moment_rows_level_6 (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift6 cert246Data.nilLevelPmask6 cert246Data.nilLevelWidth6 cert246Data.nilLevelMask6 cert246Data.nilLevelShift5 cert246Data.nilLevelPmask5 cert246Data.nilLevelWidth5 cert246Data.nilLevelMask5 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 6 cert246Data.nilLevelT6 cert246Data.nilLevelT5 t (t + 1) (t * (t + 1) / 2) = true := by sorry
