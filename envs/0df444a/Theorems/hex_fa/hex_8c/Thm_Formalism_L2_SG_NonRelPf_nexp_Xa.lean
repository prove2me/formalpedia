-- Prove2me | Theorems.hex_fa.hex_8c.Thm_Formalism_L2_SG_NonRelPf_nexp_Xa
-- name    : Formalism.L2.SG.NonRelPf.nexp_Xa
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:02:39.760723+00:00
-- url     : https://prove2.me/theorems/fa8c2f54-be1a-4e93-be59-8fea6e1a6cb5
-- title:
--   Non Rel Pf: nexp Xa
-- statement:
--   The Non Rel Pf construction uses the nexp Xa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/LiePowRPerp.lean#L196-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/LiePowRPerp.lean#L196-L201

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_87.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_LiePowRPerp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NonRelPf
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
attribute [local instance] qMod
variable {F : FlagG S r T} {Y : Module.End E S.V} (s : E)
variable {s}

theorem Formalism.L2.SG.NonRelPf.nexp_Xa (hY : Y ∈ F.LieN) (j : ℕ) {x : S.V} (hx : x ∈ F.Xa (j + 1)) : nexp Y s x - x ∈ F.Xa j := by sorry
