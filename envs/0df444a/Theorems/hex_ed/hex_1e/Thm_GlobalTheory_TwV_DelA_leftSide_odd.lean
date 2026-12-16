-- Prove2me | Theorems.hex_ed.hex_1e.Thm_GlobalTheory_TwV_DelA_leftSide_odd
-- name    : GlobalTheory.TwV.DelA.leftSide_odd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:42:29.042492+00:00
-- url     : https://prove2.me/theorems/ed1e654e-f5e4-5b65-8317-bad5b75cbf7d
-- title:
--   Del A: left Side odd
-- statement:
--   The Del A construction uses the left Side odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OperatorIdentityLeftSideComplexPoint.lean#L24-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OperatorIdentityLeftSideComplexPoint.lean#L24-L35

import Mathlib
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EvalStdFramesEqDetPowerMulBlockValue
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealPlaceBlockWeightLastEntryConsecutiveLevelsStatement
import Definitions.hex_6a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModelPartitionSizeExtensionFirstLastRowsStatement
import Definitions.hex_20.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModelPolynomialOddDegreeOfRealisesFramePolyStatement
import Definitions.hex_51.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubstitutedValueAtComplexPointOddBlocksStatement
import Definitions.hex_54.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NumeratorDivDenominatorAtComplexPointStatement
import Definitions.hex_81.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorIdentityLeftSideComplexPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA

theorem GlobalTheory.TwV.DelA.leftSide_odd (u e d d' e' : ℂ) (n : ℕ) (c s w : ℤ) (hd : d ≠ 0) (hd' : d' ≠ 0) (he : e * e = 1) (he' : e' * e' = 1)
    (hu : u = e' * d'⁻¹) :
    (u ^ ((n : ℤ) - 1) * e * d) ^ ((n : ℤ) * c - s) * (u ^ (c - s) * (u ^ n * e * d) ^ (c - (n : ℤ) * c + s)) * u ^ (w - c) * d ^ (-w)
      = (e * e') ^ w * d' ^ (-w) * (e * d⁻¹) ^ (w - c) := by sorry
