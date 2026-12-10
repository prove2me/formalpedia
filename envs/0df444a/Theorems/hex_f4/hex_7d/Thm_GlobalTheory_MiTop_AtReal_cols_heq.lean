-- Prove2me | Theorems.hex_f4.hex_7d.Thm_GlobalTheory_MiTop_AtReal_cols_heq
-- name    : GlobalTheory.MiTop.AtReal.cols_heq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T15:04:21.311777+00:00
-- url     : https://prove2.me/theorems/f47d8ebe-859c-5ba9-a9e9-fdb14a744992
-- title:
--   At Real: cols heq
-- statement:
--   The At Real construction uses the cols heq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/JointStarProductNonvanishing.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/JointStarProductNonvanishing.lean#L33-L44

import Mathlib
import Definitions.hex_97.hex_73.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PairForm
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_55.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsConjVec
import Definitions.hex_32.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MiStar2OfAnchored
import Definitions.hex_12.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateVectorCentralTwistStatement
import Definitions.hex_2f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BottomRelationOfPinStatement
import Definitions.hex_f3.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColCrdHolds
import Definitions.hex_6b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BottomHypothesisMatchingCentral
import Definitions.hex_55.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateVectorPairFormStatement
import Definitions.hex_b0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PostOnMemEEatOfCenter
import Definitions.hex_4d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodBoundIff
import Definitions.hex_18.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JointStarProductNonvanishing
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain
open Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.MiS GlobalTheory.Core.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.MiTop
noncomputable section
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.AtReal
open Formalism.IndefR.Links
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K}

theorem GlobalTheory.MiTop.AtReal.cols_heq {Df Df' : DefSide Bs} (hDf : Df = Df') {Dc : DefCols Df} {Dc' : DefCols Df'} (hD : HEq Dc Dc')
    {m : Dc.Mem} {m' : Dc'.Mem} (hm : HEq m m') :
    Dc.a m = Dc'.a m' ∧ (∀ v, HEq (Dc.Xc m v) (Dc'.Xc m' v)) ∧
      ∀ t (x : Fin (Dc.a m) → K) (x' : Fin (Dc'.a m') → K) (F : Fin (Df.nV t) → K) (F' : Fin (Df'.nV t) → K),
        HEq x x' → HEq F F' → Dc.Pt m t x F = Dc'.Pt m' t x' F' := by sorry
