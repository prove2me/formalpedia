-- Prove2me | Theorems.hex_f2.hex_0c.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_DivisorSumOrder_ordI_prodS
-- name    : UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.DivisorSumOrder.ordI_prodS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T16:01:50.727404+00:00
-- url     : https://prove2.me/theorems/f20cdd8c-cbe7-5f3d-97f3-2db7c21c61a6
-- title:
--   Divisor Sum Order: ord I prod S
-- statement:
--   The Divisor Sum Order construction uses the ord I prod S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/CoefficientDivisorHolds.lean#L43-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/CoefficientDivisorHolds.lean#L43-L55

import Definitions.hex_3e.hex_cf.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ArchInt
import Definitions.hex_49.hex_9f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LibFresh
import Definitions.hex_f5.hex_8c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CoefficientDivisorHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.DivisorSumOrder
variable {F : Type} [Field F] [NumberField F]
open Classical

theorem UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.DivisorSumOrder.ordI_prodS (T : Finset (HeightOneSpectrum (𝓞 F))) (p : HeightOneSpectrum (𝓞 F) → ℕ)
    (v : HeightOneSpectrum (𝓞 F)) : ordI v (∏ w ∈ T, w.asIdeal ^ p w) = if v ∈ T then p v else 0 := by sorry
