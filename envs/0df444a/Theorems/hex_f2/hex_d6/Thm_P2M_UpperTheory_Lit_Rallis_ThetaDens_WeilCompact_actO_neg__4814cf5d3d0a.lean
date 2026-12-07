-- Prove2me | Theorems.hex_f2.hex_d6.Thm_P2M_UpperTheory_Lit_Rallis_ThetaDens_WeilCompact_actO_neg__4814cf5d3d0a
-- name    : P2M_UpperTheory_Lit_Rallis_ThetaDens_WeilCompact_actO_neg__4814cf5d3d0a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:49:55.751936+00:00
-- url     : https://prove2.me/theorems/f2d6cd06-513e-59ce-adcc-556006082cec
-- title:
--   P2 M Upper Theory Lit Rallis Theta Dens Weil Compact act O neg  4814cf5d3d0a: P2 M Upper Theory Lit Rallis Theta Dens Weil Compact act O neg  4814cf5d3d0a
-- statement:
--   The P2 M Upper Theory Lit Rallis Theta Dens Weil Compact act O neg  4814cf5d3d0a construction uses the P2 M Upper Theory Lit Rallis Theta Dens Weil Compact act O neg  4814cf5d3d0a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RallisInnerProduct/ExistsCommonLevelSobolevBoundWeilCompact.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RallisInnerProduct/ExistsCommonLevelSobolevBoundWeilCompact.lean#L90-L93

import Mathlib
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SobContId
import Definitions.hex_36.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DRhoSumAndSobOLe
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_f3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionHeisenbergWordSupLeLevelPow
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_9a.hex_2c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_ExistsCommonLevelSobolevBoundWeilCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec delta ThetaClause)
open GlobalTheory.Core.Rk.SW (sch)
open GlobalTheory.Mem.AutSpace (SmFun)
open GlobalTheory.Size (sobO thetaLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ThetaDens
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Rallis UpperTheory.Lit.Rallis.ThetaDens UpperTheory.Lit.Rallis.ThetaDens.WeilCompact
open GlobalTheory
variable {D : D7}

theorem P2M_UpperTheory_Lit_Rallis_ThetaDens_WeilCompact_actO_neg__4814cf5d3d0a {S T : HSp D} (g : GA D S) (h : GA D T) (x : WO S T) :
    Formalism.IndefR.Datum.actO S T g h (-x) = -Formalism.IndefR.Datum.actO S T g h x := by sorry

alias «UpperTheory».«Lit».«Rallis».«ThetaDens».«WeilCompact».«actO_neg'» := P2M_UpperTheory_Lit_Rallis_ThetaDens_WeilCompact_actO_neg__4814cf5d3d0a
