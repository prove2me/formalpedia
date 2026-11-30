-- Prove2me | Theorems.hex_ed.hex_57.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_iota_inj
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nc_iota_inj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:50:32.334795+00:00
-- url     : https://prove2.me/theorems/ed57b506-1d75-5e72-97e2-157a87865539
-- title:
--   Pf: nc iota inj
-- statement:
--   The Pf construction uses the nc iota inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcIotaInj.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcIotaInj.lean#L28-L33

import Definitions.hex_c5.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcTsumOdd
import Definitions.hex_c7.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcIotaInj
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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
variable (X : Formalism.MainNotions.G.Inst D L) (Y : Formalism.MainNotions.G.LatInst D) (hT : GatTies D) (hL : Formalism.MainNotions.G.LatTied hT X Y)
  (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
  (t0 : Formalism.MainNotions.G.HH D) (ht0 : t0 ∈ Formalism.MainNotions.G.reps X (D.what₂.places.resChar w))
include hL ht0

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nc_iota_inj : Function.Injective (nc_iota Y u w hg t0) := by sorry
