-- Prove2me | Theorems.hex_f6.hex_8f.Thm_GlobalTheory_GridJoin_exists_gridPre
-- name    : GlobalTheory.GridJoin.exists_gridPre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:54:48.019506+00:00
-- url     : https://prove2.me/theorems/f68f3a05-6aa6-5041-9c05-30a5f46585f8
-- title:
--   Grid Join: exists grid Pre
-- statement:
--   The Grid Join construction uses the exists grid Pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AuxiliaryPrimeLtFirstTypePrimeOfSizes.lean#L176-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AuxiliaryPrimeLtFirstTypePrimeOfSizes.lean#L176-L181

import Mathlib
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumLatticeSameLatticedSpace
import Definitions.hex_4f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTestGridFromLevelChoiceGridStatement
import Definitions.hex_f7.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTestGridArrowsVacuaIntertwinersStatement
import Definitions.hex_0c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemPrincGLOfCong
import Definitions.hex_77.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TestGridRowZeroVerticesAgreeWeilData
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SizesOfSizeRows
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSplitPrimeAvoiding
import Definitions.hex_fd.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsAtAndSeedFacts
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_b8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOverBoth
import Definitions.hex_4d.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeCoprimeSmallConductor
import Definitions.hex_97.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPermOfCardFalse
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_2f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AuxiliaryPrimeLtFirstTypePrimeOfSizes
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin
open GlobalTheory.Grid GlobalTheory.ChiGrid
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {sc : GlobalTheory.ChiGrid.Consts}

theorem GlobalTheory.GridJoin.exists_gridPre (hDS : GlobalTheory.Published.DiscreteSeriesUpqExists) (hDC : GlobalTheory.Published.DiscreteSeriesCover)
    (hHC : GlobalTheory.Published.HarishChandraModules) (hH : HostHyp D) {large₂ : SizeData₂ D} (hs : GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.SizeRows large₂)
    {F : Face D A} (hR : GlobalTheory.Hk3.Core R F)
    (hsc : sc.cGap = 1) {G' : GlobalTheory.ChiGrid.GridData R.toLevCh sc} (W : G'.Weil) (hW : W.Over R) :
    ∃ G : GlobalTheory.Grid.GridPre R, G.Is ∧ Match G W := by sorry
