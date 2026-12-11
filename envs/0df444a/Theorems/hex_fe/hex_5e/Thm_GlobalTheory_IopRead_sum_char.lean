-- Prove2me | Theorems.hex_fe.hex_5e.Thm_GlobalTheory_IopRead_sum_char
-- name    : GlobalTheory.IopRead.sum_char
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T16:01:38.602397+00:00
-- url     : https://prove2.me/theorems/fe5e905a-5090-5072-85b5-980234aa781d
-- title:
--   Iop Read: sum char
-- statement:
--   The Iop Read construction uses the sum char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealIndicatorReadsNormPowMulIntertwinedVacuum.lean#L264-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealIndicatorReadsNormPowMulIntertwinedVacuum.lean#L264-L316

import Mathlib
import Definitions.hex_d5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCOfSd
import Definitions.hex_83.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealIndicatorReadsNormPowMulIntertwinedVacuum
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_82.Thm_GlobalTheory_HermGauss_sum_char
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 lamOf Th La Iop Qbar lamC)
open Formalism.MainNotions.StandardLatticesGL3 (TT stdL pt oddE0 Wd La0 Crv inc OhE IntU)
open GlobalTheory.NormSum (Pair intG)
open GlobalTheory.FunObj.SqNum (hatId CongOne skewLat unitBlock cosetVec)
open GlobalTheory.NormExact (Reads Setup IsFinIdl HasFinPart finPt)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (InId IsUnitDet unitChar stdFst)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdRead
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.LatVac
open Formalism.L2.DIV (starO starO_coe)
open Formalism.MainNotions.TaylorLogMetric (Hf qH U)
open Formalism.MainNotions.StandardLatticesGL3 (wdPh ee KLat)
open GlobalTheory.SkewIndex (skewEnt)
open GlobalTheory.IndefiniteRowSideFullHecke.PolarLatticePairs (matIn)
open GlobalTheory.ThetaLatticePoints (ptHom)
noncomputable section
open GlobalTheory GlobalTheory.IopRead
variable {D : D7}
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {δ : ℂ}
set_option maxHeartbeats 1600000

theorem GlobalTheory.IopRead.sum_char (hc : D.host.ccK = ⊤) (hs : Setup ψ θ S T ⊤ δ 1) {e : AE D} {𝔪 : Ideal (𝓞 D.host.E)} (h : GoodMod e 𝔪)
    (A B : AddSubgroup (VC D S.rank T.rank)) (hA : A = (stdMat D S.rank T.rank).map (ptHom D ⊤ δ S.rank T.rank))
    (hB : B = (skewMat D 𝔪 S.rank T.rank).map (ptHom D ⊤ δ S.rank T.rank)) [Fintype (B ⧸ A.addSubgroupOf B)]
    (z : B ⧸ A.addSubgroupOf B → Matrix (Fin T.rank) (Fin S.rank) D.host.E) (hz : ∀ q, z q ∈ skewMat D 𝔪 S.rank T.rank)
    (hz' : ∀ q, ptHom D ⊤ δ S.rank T.rank (z q) = ((Quotient.out q : B) : VC D S.rank T.rank)) (t : WO S T) :
    ∑ q, ψ (symplO S T t (cA D e • finTens 1 (-z q))) * halfInd e (latO S T (stdL D S.rank : Set (Fin S.rank → D.host.E))
      (stdL D T.rank : Set (Fin T.rank → D.host.E)) fun _ => True) t =
      (Fintype.card (B ⧸ A.addSubgroupOf B) : ℂ) * cosInd e 𝔪 rfl rfl 0 t := by sorry
