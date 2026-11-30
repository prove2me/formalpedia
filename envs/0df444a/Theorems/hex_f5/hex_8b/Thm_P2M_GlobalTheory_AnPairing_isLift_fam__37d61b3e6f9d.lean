-- Prove2me | Theorems.hex_f5.hex_8b.Thm_P2M_GlobalTheory_AnPairing_isLift_fam__37d61b3e6f9d
-- name    : P2M_GlobalTheory_AnPairing_isLift_fam__37d61b3e6f9d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:46:48.212354+00:00
-- url     : https://prove2.me/theorems/f58b9fd8-0529-4ef9-a7e7-fc7078f5ab5c
-- title:
--   P2 M Global Theory An Pairing is Lift fam  37d61b3e6f9d: P2 M Global Theory An Pairing is Lift fam  37d61b3e6f9d
-- statement:
--   The P2 M Global Theory An Pairing is Lift fam  37d61b3e6f9d construction uses the P2 M Global Theory An Pairing is Lift fam  37d61b3e6f9d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPhiEqShift.lean#L104-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPhiEqShift.lean#L104-L112

import Mathlib
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPhiEqShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AnPairing
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open FrameValue TwistedTheta
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
  {D : DegPre ℂ} [Module O D.X] {oa : D.OAct O} (d : GtDict D oa)

theorem P2M_GlobalTheory_AnPairing_isLift_fam__37d61b3e6f9d (α : d.A.X) (z : Fin d.A.gB → ℂ) :
    IsLift d.u (DegPre.famφ D ℂ (d.eX α)) (ptB d z).left ![z, z + d.A.ct α, d.A.ct α, 0] := by sorry

alias «GlobalTheory».«AnPairing».«isLift_famφ» := P2M_GlobalTheory_AnPairing_isLift_fam__37d61b3e6f9d
