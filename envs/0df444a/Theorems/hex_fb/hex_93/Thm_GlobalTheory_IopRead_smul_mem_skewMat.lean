-- Prove2me | Theorems.hex_fb.hex_93.Thm_GlobalTheory_IopRead_smul_mem_skewMat
-- name    : GlobalTheory.IopRead.smul_mem_skewMat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T16:03:15.134506+00:00
-- url     : https://prove2.me/theorems/fb930bcf-633e-5753-92a6-c48940aa1111
-- title:
--   Iop Read: smul mem skew Mat
-- statement:
--   The Iop Read construction uses the smul mem skew Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealIndicatorReadsNormPowMulIntertwinedVacuum.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealIndicatorReadsNormPowMulIntertwinedVacuum.lean#L44-L46

import Mathlib
import Definitions.hex_d5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCOfSd
import Definitions.hex_83.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealIndicatorReadsNormPowMulIntertwinedVacuum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.IopRead.smul_mem_skewMat {𝔪 : Ideal (𝓞 D.host.E)} {a d : ℕ} (c : 𝓞 D.host.E) {z : Matrix (Fin d) (Fin a) D.host.E}
    (hz : z ∈ skewMat D 𝔪 a d) : (c : D.host.E) • z ∈ skewMat D 𝔪 a d := by sorry
