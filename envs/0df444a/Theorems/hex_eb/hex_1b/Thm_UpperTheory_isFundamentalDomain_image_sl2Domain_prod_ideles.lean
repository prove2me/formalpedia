-- Prove2me | Theorems.hex_eb.hex_1b.Thm_UpperTheory_isFundamentalDomain_image_sl2Domain_prod_ideles
-- name    : UpperTheory.isFundamentalDomain_image_sl2Domain_prod_ideles
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T02:31:25.512506+00:00
-- url     : https://prove2.me/theorems/eb1bf9ba-4e08-57d4-b3c5-e502a852fa6b
-- title:
--   Upper Theory: is Fundamental Domain image sl2 Domain prod ideles
-- statement:
--   The Upper Theory construction uses the is Fundamental Domain image sl2 Domain prod ideles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicSL2/IsFundamentalDomainImageSl2DomainProdIdeles.lean#L11-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicSL2/IsFundamentalDomainImageSl2DomainProdIdeles.lean#L11-L58

import Definitions.hex_5b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_MeasurableSetUS
import Definitions.hex_73.hex_0f.Def_Development_AutomorphicArithmetic_AdelicSL2_IsOpenEmbeddingProjection
import Definitions.hex_bd.hex_37.Def_Development_AutomorphicArithmetic_AdelicSL2_ExistsGl2RatSmulMemRangeAdelicSL2IdeleMap
import Definitions.hex_e6.hex_54.Def_Development_AutomorphicArithmetic_AdelicSL2_EqSl2RatMulOfGl2RatSmulAdelicSL2IdeleMapEq
import Definitions.hex_5e.hex_02.Def_Development_AutomorphicArithmetic_AdelicSL2_ExistsHaarRestrictRangeSl2IdeleMapEqSmulProd
import Definitions.hex_e4.hex_6d.Def_Development_AutomorphicArithmetic_AdelicSL2_IsFundamentalDomainImageSl2DomainProdIdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Cp UpperTheory.ConvolutionTheory.RankTwoDescent.Cp.Fb
open scoped Pointwise Classical ENNReal NNReal

theorem UpperTheory.isFundamentalDomain_image_sl2Domain_prod_ideles :
    ∀ (M : Meas ℚ) (U : UMeas) (μ : Measure GG) [μ.IsHaarMeasure], IsFundamentalDomain Ga (pm '' (M.D ×ˢ Set.univ)) μ := by sorry
