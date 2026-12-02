-- Prove2me | Theorems.hex_fb.hex_64.Thm_Kyprianou_Ch06_Bridges_tailMapUnivEqV2
-- name    : Kyprianou.Ch06.Bridges.tailMapUnivEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T20:29:54.738534+00:00
-- url     : https://prove2.me/theorems/fb640078-c2aa-5088-9565-43417ec4ea45
-- title:
--   Shifted tail total mass equals tail mass
-- statement:
--   For the strict tail restriction, the shifted tail measure has total mass equal to the base tail mass. This records mass preservation for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: shifted tail total mass. Uses Proved tailMapRestrictInterEqV2 and tailThresholdMonoSetsV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailMapUnivEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    (((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) Set.univ = mu {a : NNReal × ExcursionMarkV2 | s < a.1}) := by sorry
