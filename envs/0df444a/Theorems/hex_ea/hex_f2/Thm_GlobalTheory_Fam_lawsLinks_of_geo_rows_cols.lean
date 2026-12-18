-- Prove2me | Theorems.hex_ea.hex_f2.Thm_GlobalTheory_Fam_lawsLinks_of_geo_rows_cols
-- name    : GlobalTheory.Fam.lawsLinks_of_geo_rows_cols
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:32:37.286604+00:00
-- url     : https://prove2.me/theorems/eaf2854e-775f-51c2-ab3b-410147601f0d
-- title:
--   Fam: laws Links of geo rows cols
-- statement:
--   The Fam construction uses the laws Links of geo rows cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryFamilyColumnData.lean#L46-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryFamilyColumnData.lean#L46-L199

import Mathlib
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_6c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnFramesRdApply
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_5e.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_QLev
import Definitions.hex_b7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StepZeroTwistReferenceTupleEqId
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsRootOfSUnitRatioUpToRootOfUnityClosureLaws
import Definitions.hex_55.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ListProdMapNeZero
import Definitions.hex_a3.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReferenceTupleFamilyPeriodEqPeriod
import Definitions.hex_41.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumRealEq
import Definitions.hex_7c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamUnitaryHolds
import Definitions.hex_1d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypeDataUnitShiftRelationStatement
import Definitions.hex_a0.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawTotalConstantRatioOfFactorRatiosStatement
import Definitions.hex_65.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLatticeFramePinsFiniteIntegralLawsStatement
import Definitions.hex_67.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NonzeroScalarsRootsOfUnityStatement
import Definitions.hex_f6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RankOneGramRelationStatement
import Definitions.hex_f8.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_QuadraticFamilyLevelIdentityStatement
import Definitions.hex_f0.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueFamilyTopRowStatement
import Definitions.hex_57.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealEqualityOfColumnsStatement
import Definitions.hex_42.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainIdealIndexProductStatement
import Definitions.hex_1f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DefiniteLiftCommLevelPrimeOperatorsStatement
import Definitions.hex_9c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FamilyRowsColumnsValidStatement
import Definitions.hex_e2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawKernelLiftCombinationOfDefiniteClassDataStatement
import Definitions.hex_94.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastPeriodFactorizationOfClassDataStatement
import Definitions.hex_24.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawScalarFormsContinuousAutomorphicCentralStatement
import Definitions.hex_3e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawTupleKernelBackOfClassKernelDataStatement
import Definitions.hex_5f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastPeriodClassesGiveTailReadingStatement
import Definitions.hex_08.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLiftExactConstantProofStatement
import Definitions.hex_4b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RootOfUnityThetaTwistStatement
import Definitions.hex_ef.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypeDataLocalRelationStatement
import Definitions.hex_5d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryFamilyColumnData
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_03.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_fam
import Theorems.hex_12.hex_87.Thm_Formalism_L2_Th1_F_Hk1_row
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_04.hex_4c.Thm_GlobalTheory_RepsObj_row

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam GlobalTheory.Mem.Col2 ValuativeRel IsLocalRing
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Fam.lawsLinks_of_geo_rows_cols : GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.StrongApproxSU → ∀ {B : GlobalTheory.Mem.Base} {X : GlobalTheory.Mem.PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)} {L : SizeData₂ (I.rec7 l Z)} {hT : GatTies (I.rec7 l Z)} {Gi : Formalism.MainNotions.G.Inst (I.rec7 l Z) L} {Gl : Formalism.MainNotions.G.LatInst (I.rec7 l Z)} {Kc : Formalism.MainNotions.G.Consts} {Yd : DivX (I.rec7 l Z)} {cX : ExtraC} {ex : Extra (I.rec7 l Z) L hT Gi Gl Kc Yd cX} (W : RealPack ex), AllTrue W → ∀ (u : B.Word) (a : GeoAll W u), a.Is → a.True → ∀ row, (∀ t, (row t).Is) → (∀ t t', (row t).Same (row t')) → (∀ k : Cst a, ∃ col w₀ w F, GlobalTheory.AdForm.FamCol (a.fam row col) ∧ ColOut (row := row) (col := col) k w₀ w F) → ∃ col, (a.fam row col).RowOK ∧ LawsX (a.fam row col).t ∧ ChartZero (a.fam row col) ∧ LinkTail (a.fam row col) ∧ LinkComm (a.fam row col) ∧ RatioQ (a.fam row col) := by sorry
