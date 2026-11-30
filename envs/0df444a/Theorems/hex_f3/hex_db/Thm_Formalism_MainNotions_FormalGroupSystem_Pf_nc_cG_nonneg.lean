-- Prove2me | Theorems.hex_f3.hex_db.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_cG_nonneg
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nc_cG_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:29:15.53817+00:00
-- url     : https://prove2.me/theorems/f3dbf612-ec4a-498d-a24b-402e425862e7
-- title:
--   Pf: nc c G nonneg
-- statement:
--   The Pf construction uses the nc c G nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcCGNonneg.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcCGNonneg.lean#L17-L20

import Definitions.hex_0b.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LambdaIndexTwo
import Definitions.hex_e2.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcCGNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nc_cG_nonneg : 0 ≤ Formalism.MainNotions.G.cG L := by sorry
