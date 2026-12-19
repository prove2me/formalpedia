-- Prove2me | Theorems.hex_fc.hex_dd.Thm_UpperTheory_ConvolutionTheory_R_Cc2_int_le
-- name    : UpperTheory.ConvolutionTheory.R.Cc2.int_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T19:29:01.936236+00:00
-- url     : https://prove2.me/theorems/fcdd28f5-9b55-5200-9937-21693a35fdfb
-- title:
--   Cc2: int le
-- statement:
--   The Cc2 construction uses the int le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/NormCharacterPowers/ClassChar2.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/NormCharacterPowers/ClassChar2.lean#L33-L38

import Definitions.hex_74.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_SumSatUnit
import Definitions.hex_42.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_Decomp
import Definitions.hex_7e.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_PartBOfDecomposition
import Definitions.hex_38.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_SymmetricAdjointFrobenius_QuadOf
import Definitions.hex_1b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlobalArtinReciprocityHolds
import Definitions.hex_6d.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_ClassChar2
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.HeckeGal
  GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Published
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R
open UpperTheory.ConvolutionTheory.R.Cc2

theorem UpperTheory.ConvolutionTheory.R.Cc2.int_le {M Ω : Type} [Field M] [NumberField M] [Field Ω] [Algebra M Ω] (A : ValuationSubring Ω) (x : 𝓞 M) :
    A.valuation (algebraMap M Ω x) ≤ 1 := by sorry
