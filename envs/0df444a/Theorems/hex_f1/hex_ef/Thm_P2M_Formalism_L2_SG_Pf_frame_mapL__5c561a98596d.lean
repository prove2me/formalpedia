-- Prove2me | Theorems.hex_f1.hex_ef.Thm_P2M_Formalism_L2_SG_Pf_frame_mapL__5c561a98596d
-- name    : P2M_Formalism_L2_SG_Pf_frame_mapL__5c561a98596d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:05:05.495697+00:00
-- url     : https://prove2.me/theorems/f1ef0eb0-775e-4eb7-a198-60a3056bd030
-- title:
--   P2 M Formalism L2 SG Pf frame map L  5c561a98596d: P2 M Formalism L2 SG Pf frame map L  5c561a98596d
-- statement:
--   The P2 M Formalism L2 SG Pf frame map L  5c561a98596d construction uses the P2 M Formalism L2 SG Pf frame map L  5c561a98596d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L153-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L153-L154

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT)
variable {T T' : E}

theorem P2M_Formalism_L2_SG_Pf_frame_mapL__5c561a98596d (F : LFlag S r T) : frame (mapL β hβ F) = fun a => β (frame F a) := by sorry

alias «Formalism».«L2».«SG».«Pf».«frame_mapL'» := P2M_Formalism_L2_SG_Pf_frame_mapL__5c561a98596d
