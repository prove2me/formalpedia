-- Prove2me | Theorems.hex_f3.hex_49.Thm_GlobalTheory_FlagBaseChange_isUnit_frFac
-- name    : GlobalTheory.FlagBaseChange.isUnit_frFac
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:46:29.873484+00:00
-- url     : https://prove2.me/theorems/f349b170-9dc4-5bdb-b4aa-d19bc5a4efad
-- title:
--   Flag Base Change: is Unit fr Fac
-- statement:
--   The Flag Base Change construction uses the is Unit fr Fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalFlagScaledFrameEqBaseChangeFlag.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalFlagScaledFrameEqBaseChangeFlag.lean#L15-L24

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_a8.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Ia
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalFlagScaledFrameEqBaseChangeFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlagBaseChange

theorem GlobalTheory.FlagBaseChange.isUnit_frFac {D : D7} {T : D.host.E} (G : LFlag (VS D) D.R.rS T) (Z : LocDat D) (p : PlF D)
    (A : LocNG.FrameD (locH Z p) D.R.rS) (hA : A.f = fun a => frFac Z.δ p a • baseChange₂ D p (frame G a))
    (b : Fin D.R.rS) : IsUnit (frFac Z.δ p b.castSucc) := by sorry
