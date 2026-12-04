-- Prove2me | Theorems.hex_f6.hex_37.Thm_Formalism_L2_SG_RealObj_EnergyIntLoc_rmulE_coe
-- name    : Formalism.L2.SG.RealObj.EnergyIntLoc.rmulE_coe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:54:45.904808+00:00
-- url     : https://prove2.me/theorems/f637521e-ce80-58e6-874a-cfbe3fcff03c
-- title:
--   Energy Int Loc: rmul E coe
-- statement:
--   The Energy Int Loc construction uses the rmul E coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UMatInvMul.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UMatInvMul.lean#L35-L36

import Mathlib
import Definitions.hex_d1.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MuNcHaar
import Definitions.hex_39.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UMatInvMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.L2.SG.RealObj.EnergyIntTor Formalism.L2.SG.Pf.WuBL
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyIntLoc
variable {k r : ℕ}

theorem Formalism.L2.SG.RealObj.EnergyIntLoc.rmulE_coe (b bi : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hb : b * bi = 1)
    (hbi : bi * b = 1) : ⇑(rmulE (k := k) (r := r) b bi hb hbi) = Formalism.FourierDecayAlt.B.rmulF b := by sorry
