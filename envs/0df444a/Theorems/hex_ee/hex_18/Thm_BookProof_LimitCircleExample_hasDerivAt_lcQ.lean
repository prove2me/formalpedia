-- Prove2me | Theorems.hex_ee.hex_18.Thm_BookProof_LimitCircleExample_hasDerivAt_lcQ
-- name    : BookProof.LimitCircleExample.hasDerivAt_lcQ
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T11:37:10.407214+00:00
-- url     : https://prove2.me/theorems/ee1835d9-5384-4edf-ab90-9136f7c67ca9
-- title:
--   `BookProof.LimitCircleExample.hasDerivAt_lcQ` (x : ℝ) : HasDerivAt lcQ (lcQ' x) x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterLimitCircleExample`.
--
--   `BookProof.LimitCircleExample.hasDerivAt_lcQ` (x : ℝ) : HasDerivAt lcQ (lcQ' x) x
--
--   Formalization note: Lean 4 identifier `BookProof.LimitCircleExample.hasDerivAt_lcQ`.

-- Generated from ChapterLimitCircleExample.lean — theorem BookProof.LimitCircleExample.hasDerivAt_lcQ
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_6e.hex_9f.Def_ChapterWallDeficiencyObstruction
import Mathlib
import Definitions.hex_b6.hex_c7.Def_ChapterLimitCircleExample
open BookProof.LimitCircleExample



open MeasureTheory Real
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa
open BookProof.WallDeficiencyObstruction

noncomputable section

theorem BookProof.LimitCircleExample.hasDerivAt_lcQ (x : ℝ) : HasDerivAt lcQ (lcQ' x) x := by sorry
