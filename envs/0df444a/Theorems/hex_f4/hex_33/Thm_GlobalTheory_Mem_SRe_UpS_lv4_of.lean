-- Prove2me | Theorems.hex_f4.hex_33.Thm_GlobalTheory_Mem_SRe_UpS_lv4_of
-- name    : GlobalTheory.Mem.SRe.UpS.lv4_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T11:04:18.098766+00:00
-- url     : https://prove2.me/theorems/f4335e1b-61d6-544a-a94f-0bd34e807126
-- title:
--   Up S: lv4 of
-- statement:
--   The Up S construction uses the lv4 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelThreeToFour.lean#L103-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelThreeToFour.lean#L103-L126

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_a5.hex_a9.Def_Formalism_PeriodIntegrals_BesselMapUniq
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaChr
import Definitions.hex_65.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_UpLReStage
import Definitions.hex_cd.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotLv3MvFixH
import Definitions.hex_17.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSpectralObjectsOverReplacedStagesStatement
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColsTiedSym
import Definitions.hex_e7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RangeEEAndNorm
import Definitions.hex_b5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSStageTrue
import Definitions.hex_c2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GapHypOfNodes
import Definitions.hex_51.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSPackIntegrable
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiscreteSeriesFormalDegreeProductStatement
import Definitions.hex_07.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueScaleIsScale
import Definitions.hex_20.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VolumesEqMassesOfUnfold
import Definitions.hex_de.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHyperplaneVolumeRatioSiegelWeil
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarCoeffOfEqReverse
import Definitions.hex_b4.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LabelEqOfMemSuppSpan
import Definitions.hex_b6.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelThreeToFour
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_05.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_gap
import Theorems.hex_48.hex_ff.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gap
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_89.hex_a4.Thm_GlobalTheory_Core_Rk_RowsInh_gap
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_17.hex_53.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MFix_gap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe GlobalTheory.Mem.SRe.UpS
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.DIV
  Formalism.L2.SG.RowDict Formalism.L2.SG.ConcreteSettingExists Formalism.MainNotions Formalism.L2.Forms MeasureTheory NumberField IsDedekindDomain
  GlobalTheory.EX GlobalTheory.Mem GlobalTheory.Mem.R3.Tr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.SRe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T}
set_option maxHeartbeats 8000000

theorem GlobalTheory.Mem.SRe.UpS.lv4_of {hL : GlobalTheory.Published.LocalLanglandsGL} (p : Prm hL) (hS : p.S = SExt.none) (hM : LevelThreeCondition p.s) (hN : SatNew) (hR : RealOf)
    (hP : PackEx) (hV : ∀ D : D7, VolTieG D → StandardLattice.VolumeEqMass₂ D) (hE : ∀ D : D7, GlobalTheory.GLq.ESerTie D → IdempotentRealFixed D) (hO : K.Over B.toPre)
    (a : w.Lt) (l : Lv3 p.s K w a) (gap : GapHyp (Late.D a)) (hdel : a.S.s.Del = (Delv K.s K.cD : ℚ))
    (hs : a.S.s.cdScale = Vol.trueScale a.G.cd) (hd : ∀ τ, a.S.dsig τ = Vol.trueDsig B.R (B.hc τ))
    (loc : Formalism.L2.SG.Pf.LocCP.LocTied (Late.D a)) : ∃ b : w.Lt, Nonempty (Lv4 p.s K w b) := by sorry
