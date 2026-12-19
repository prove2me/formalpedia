-- Prove2me | Theorems.hex_fe.hex_50.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_LocalCharacterUnits_psi_split
-- name    : UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalCharacterUnits.psi_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T17:43:08.501899+00:00
-- url     : https://prove2.me/theorems/fe5030ea-f8d3-5abc-b73a-8ef0f75b7f9d
-- title:
--   Local Character Units: psi split
-- statement:
--   The Local Character Units construction uses the psi split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/CharacterProductHolds.lean#L47-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/CharacterProductHolds.lean#L47-L88

import Definitions.hex_72.hex_75.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HcToIdele
import Definitions.hex_0b.hex_d7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CharacterProductHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_ff.hex_b6.Thm_Formalism_LFunctionChainParameters_LBr2_psi_split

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
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published GroundTheory.LocalField
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalCharacterUnits
open L4 GroundTheory.Automorphic.GodementSection
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalCharacterUnits.psi_split (S : Finset (HeightOneSpectrum (𝓞 F))) (x : Af F)
    (hx : ∀ w ∉ S, x w ∈ localInvDifferent w) :
    ((finiteAdelicChar F x : Circle) : ℂ) = ∏ v ∈ S, ((localAdelicChar F v (x v) : Circle) : ℂ) := by sorry
