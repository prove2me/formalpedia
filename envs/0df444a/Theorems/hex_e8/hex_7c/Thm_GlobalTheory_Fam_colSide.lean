-- Prove2me | Theorems.hex_e8.hex_7c.Thm_GlobalTheory_Fam_colSide
-- name    : GlobalTheory.Fam.colSide
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T07:28:05.643551+00:00
-- url     : https://prove2.me/theorems/e87cf4d3-3c94-5124-97ea-e35d34efb975
-- title:
--   Fam: col Side
-- statement:
--   The Fam construction uses the col Side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryFamilyInvariance.lean#L53-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryFamilyInvariance.lean#L53-L240

import Mathlib
import Definitions.hex_19.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColNone
import Definitions.hex_f4.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Live
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_15.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumHermitianPair
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsRootOfSUnitRatioUpToRootOfUnityClosureLaws
import Definitions.hex_d8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryExistsKernelStatement
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryTwistLocalDataStatement
import Definitions.hex_0a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryTwistLocalValueStatement
import Definitions.hex_96.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryJointTwistDataStatement
import Definitions.hex_9a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryJointTwistValueStatement
import Definitions.hex_b1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryJointTwistRelationStatement
import Definitions.hex_a0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryFamilyFinalStatement
import Definitions.hex_f7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryJointTwistIdentityStatement
import Definitions.hex_19.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryJointTwistBoundStatement
import Definitions.hex_14.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainKernelPreservesRamifiedFormsLiveChartsStatement
import Definitions.hex_93.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryCommutationDatumStatement
import Definitions.hex_22.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryRowPairRelationAltBis
import Definitions.hex_88.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryExistsVolumeDataStatement
import Definitions.hex_4c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryQuadraticTwistLevelStatement
import Definitions.hex_a9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryRowColumnEntryStatement
import Definitions.hex_9c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FamilyRowsColumnsValidStatement
import Definitions.hex_f6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RankOneGramRelationStatement
import Definitions.hex_49.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawTwistPlaceLawsOfRootOfUnityRescalingStatement
import Definitions.hex_38.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPrimeOperatorsActRamifiedColumnsVanishingStatement
import Definitions.hex_14.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainKernelPreservesRamifiedFormsLiveChartsStatement
import Definitions.hex_10.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BottomSphericalCardWeightIndexStatement
import Definitions.hex_50.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryFamilyInvariance
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_03.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_fam
import Theorems.hex_12.hex_87.Thm_Formalism_L2_Th1_F_Hk1_row
import Theorems.hex_23.hex_f7.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorLiftingHypotheses_fld
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_04.hex_4c.Thm_GlobalTheory_RepsObj_row
import Theorems.hex_67.hex_72.Thm_GlobalTheory_UnipRead_col
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.AdForm GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Fam GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SplitWeil
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] GlobalTheory.Fam.GeoAll.fld GlobalTheory.Fam.GeoAll.val GlobalTheory.Fam.GeoAll.top GlobalTheory.Fam.GeoAll.loc

theorem GlobalTheory.Fam.colSide : GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → ∀ {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)} {L : SizeData₂ (I.rec7 l Z)} {hT : GatTies (I.rec7 l Z)} {Gi : Formalism.MainNotions.G.Inst (I.rec7 l Z) L} {Gl : Formalism.MainNotions.G.LatInst (I.rec7 l Z)} {Kc : Formalism.MainNotions.G.Consts} {Yd : DivX (I.rec7 l Z)} {cX : ExtraC} {ex : Extra (I.rec7 l Z) L hT Gi Gl Kc Yd cX} (W : RealPack ex), AllTrue W → ∀ (u : B.Word) (a : GeoAll W u), a.Is → a.True → (∀ r s, (a.g.oT B.R.m rfl).iA r s = if r.val = s.val then 1 else 0) → ∀ (k : Cst a) row, (∀ t, (row t).Is) → (∀ t t', (row t).Same (row t')) → ∃ col w₀ w F, FamCol (a.fam row col) ∧ ColOut (a := a) k (row := row) (col := col) w₀ w F := by sorry
