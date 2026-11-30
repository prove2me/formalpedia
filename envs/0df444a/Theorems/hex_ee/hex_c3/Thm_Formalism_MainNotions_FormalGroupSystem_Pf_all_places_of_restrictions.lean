-- Prove2me | Theorems.hex_ee.hex_c3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_all_places_of_restrictions
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.all_places_of_restrictions
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:21:51.207598+00:00
-- url     : https://prove2.me/theorems/eec36102-369b-514b-b4e0-9eed1cfab33d
-- title:
--   Pf: all places of restrictions
-- statement:
--   The Pf construction uses the all places of restrictions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AllPlacesOfRestrictions.lean#L37-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AllPlacesOfRestrictions.lean#L37-L56

import Definitions.hex_06.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelExpansionOfRestrictions
import Definitions.hex_a3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AllPlacesOfRestrictions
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
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.all_places_of_restrictions (D : Formalism.BasicNotions.D7) (Y : Pend X) (hA : admitted D X Y)
    (hE : RestSExpA X) (hI : RestSIntA X) : ExpansionsMultiply D X Y := by sorry
