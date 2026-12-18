-- Prove2me | Theorems.hex_e3.hex_89.Thm_GlobalTheory_VacRealPf_real_of
-- name    : GlobalTheory.VacRealPf.real_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:03:49.000063+00:00
-- url     : https://prove2.me/theorems/e38924cd-789b-5444-bd40-fe549d30dfb5
-- title:
--   Vac Real Pf: real of
-- statement:
--   The Vac Real Pf construction uses the real of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnfoldedVacuaAreRealDatumLargeDepth.lean#L92-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnfoldedVacuaAreRealDatumLargeDepth.lean#L92-L96

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_de.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselThetaContractionExtendByZeroVacuumSmoothStatement
import Definitions.hex_15.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapPreservesVacuumProofStatement
import Definitions.hex_61.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumOfVacuaIsVacuumBothStatement
import Definitions.hex_43.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticesConsecutiveStep
import Definitions.hex_59.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AddCharSymplecticFinitePartRestEqOne
import Definitions.hex_d9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianAdjointSymplecticActionThetaHeisenberg
import Definitions.hex_8a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumIsTwoVariableThetaFunction
import Definitions.hex_e3.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopOrthAtEmb
import Definitions.hex_d1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowLatticesGoodPositionLargeDepthStatement
import Definitions.hex_c7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawUnfoldedVacuaOfShapeProof
import Definitions.hex_7a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldedVacuaAreRealDatumLargeDepth
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.VacRealPf
variable {D : D7}
variable {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} (ch : Choice R)

theorem GlobalTheory.VacRealPf.real_of {ψ : AddChar (AF D.host.F) ℂ} {X S X' : HSp D} {LA : GlobalTheory.FinPl.Lat X} {LS : GlobalTheory.FinPl.Lat S}
    {LA' : GlobalTheory.FinPl.Lat X'} {C : WO X S → WO S X' → ℂ} (h : IsBiTheta ψ X S X' C)
    (h' : GlobalTheory.FinPl.BiVacAt ψ LA LS LA' (fun _ => True) C) :
    IsBiVac ψ X S X' (LA : Set _) (LS : Set _) (LA' : Set _) C ∧ IsBiSmooth C := by sorry
