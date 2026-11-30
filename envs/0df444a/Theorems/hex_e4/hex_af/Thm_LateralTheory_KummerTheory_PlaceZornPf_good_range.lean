-- Prove2me | Theorems.hex_e4.hex_af.Thm_LateralTheory_KummerTheory_PlaceZornPf_good_range
-- name    : LateralTheory.KummerTheory.PlaceZornPf.good_range
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:36:13.076518+00:00
-- url     : https://prove2.me/theorems/e4affb63-b6f9-5294-b5cd-2556ed6521f5
-- title:
--   Place Zorn Pf: good range
-- statement:
--   The Place Zorn Pf construction uses the good range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PlaceExPfZorn.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PlaceExPfZorn.lean#L9-L12

import Definitions.hex_16.hex_f6.Def_Development_EtaleCohomology_KummerTheory_PlaceExPf
import Definitions.hex_c9.hex_ae.Def_Development_EtaleCohomology_KummerTheory_PlaceExPfZorn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.PlaceZornPf
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem LateralTheory.KummerTheory.PlaceZornPf.good_range : PlaceGood k K (LocalSubring.range (algebraMap k K)) := by sorry
