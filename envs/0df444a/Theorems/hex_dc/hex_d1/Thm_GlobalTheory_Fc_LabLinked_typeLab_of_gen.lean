-- Prove2me | Theorems.hex_dc.hex_d1.Thm_GlobalTheory_Fc_LabLinked_typeLab_of_gen
-- name    : GlobalTheory.Fc.LabLinked.typeLab_of_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T09:05:56.543753+00:00
-- url     : https://prove2.me/theorems/dcd169bb-ccbe-5dd9-9b94-9939d96c2ef8
-- title:
--   Lab Linked: type Lab of gen
-- statement:
--   The Lab Linked construction uses the type Lab of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/GoodFtEntries.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/GoodFtEntries.lean#L31-L47

import Mathlib
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_53.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OExt
import Definitions.hex_d4.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RootsOfUnityRingLeWittIntegers
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StrictHenselianAcyclic
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_a8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowTruthOfLabelTieStatement
import Definitions.hex_55.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConstructedSpectralObjectsIrreducibilityConditioStatement
import Definitions.hex_d9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsTerAlt
import Definitions.hex_df.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodFtEntries
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_da.hex_a8.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_rep
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.HeightCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.TypeRec.factG GlobalTheory.LabPin.instCM
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.LabLinked
set_option maxHeartbeats 2000000

theorem GlobalTheory.Fc.LabLinked.typeLab_of_gen (hG : GlobalTheory.GLq.Green) (hZ : GlobalTheory.Published.ZelevinskyPolynomialRing) (hDZ : GlobalTheory.Published.DepthZeroInertia)
    {hL : GlobalTheory.Published.LocalLanglandsGL} {D : D7} {cf : CharFrame D} {nch : NChoice D} {tp : TupTied D cf nch}
    (a : NAt hL D cf nch tp)
    (hl : GlobalTheory.SerSys.LabTie D fun k => @GlobalTheory.Mem.TypePl.labDat (D.host.g k) ⟨D.host.g_prime k⟩) (hp : GenPin a)
    (rep : D.what₂.FT → Formalism.L2.NG.FinTyp D.host.E D.R.r) (hrep : HEq a.nt.rep rep) : GlobalTheory.LabPin.TypeLab D rep := by sorry
