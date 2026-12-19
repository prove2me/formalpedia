-- Prove2me | Theorems.hex_ec.hex_b2.Thm_CrystallineSemistableComparison_crystallineComparison_bInEx
-- name    : CrystallineSemistableComparison.crystallineComparison.bInEx
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:28:07.581391+00:00
-- url     : https://prove2.me/theorems/ecb22ee6-1ac1-5ace-9665-2846d949bbdb
-- title:
--   crystalline Comparison: b In Ex
-- statement:
--   The crystalline Comparison construction uses the b In Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/TeichmullerRootsUnity/BInEx.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/TeichmullerRootsUnity/BInEx.lean#L16-L31

import Mathlib
import Definitions.hex_b5.hex_79.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_TUnit
import Definitions.hex_7c.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FirstChernCompatibleL
import Definitions.hex_3e.hex_aa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_AtlasOf
import Definitions.hex_94.hex_ae.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_BInEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison
open CrystallineSemistableComparison CrystallineSemistableComparison.crystallineComparison

theorem CrystallineSemistableComparison.crystallineComparison.bInEx : BInEx := by sorry
