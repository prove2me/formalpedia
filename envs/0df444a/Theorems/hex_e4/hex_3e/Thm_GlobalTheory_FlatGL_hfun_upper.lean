-- Prove2me | Theorems.hex_e4.hex_3e.Thm_GlobalTheory_FlatGL_hfun_upper
-- name    : GlobalTheory.FlatGL.hfun_upper
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:12:54.570766+00:00
-- url     : https://prove2.me/theorems/e43eb0d3-9d1d-5d96-bbfb-df0c24958977
-- title:
--   Flat GL: hfun upper
-- statement:
--   The Flat GL construction uses the hfun upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatSectionFrameInvariance.lean#L96-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatSectionFrameInvariance.lean#L96-L138

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_d6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecValAt
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointPullbackComparison
import Definitions.hex_a4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExOfFlatWtSome
import Definitions.hex_3a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedSectionExponentShift
import Definitions.hex_f4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFrameChangeByMatrices
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_30.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeByMatricesReflAndComp
import Definitions.hex_91.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInvariantGLOfUpperTriangularRightInvariantStatement
import Definitions.hex_c4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeComposeInvertBaseChangeTriangular
import Definitions.hex_00.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLieCombIffIsCombAt
import Definitions.hex_28.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionFrameInvariance
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
open Formalism.L2.LamCM GlobalTheory.Frames
noncomputable section
open GlobalTheory GlobalTheory.FlatGL
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
open Classical
variable {k : Type} [Field k] [Algebra c.F k] (τ : Psi H) {f : Rul Xo c} (y₀ : FrPt Xo c k)
  (G : MvPolynomial (FrVar Dw.mult) k)

theorem GlobalTheory.FlatGL.hfun_upper (hf : f ∈ secZ Xo c (exOf Dw (flatWt Dw τ) 0))
    (hGY : ∀ (y' : FrPt Xo c k) (Y : ∀ b : E →+* ℂ, Matrix (Fin (Dw.mult b)) (Fin (Dw.mult b)) k),
      (∀ b, (Y b).det ≠ 0) → FrChg (fun b => (Y b).transpose) 1 y₀ y' → (∏ b, (Y b).det) * evR Xo c f y' = evalFr G Y)
    (X : ∀ b : E →+* ℂ, Matrix (Fin (Dw.mult b)) (Fin (Dw.mult b)) k) (hX : ∀ b, (X b).det ≠ 0) (b : E →+* ℂ)
    (T : Matrix (Fin (Dw.mult b)) (Fin (Dw.mult b)) k) (hT : T.det ≠ 0) (htri : T.BlockTriangular id) :
    hfun Dw τ G (Function.update X b (X b * T)) = hfun Dw τ G X := by sorry
