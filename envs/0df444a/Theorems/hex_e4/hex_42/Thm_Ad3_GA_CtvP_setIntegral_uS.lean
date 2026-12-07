-- Prove2me | Theorems.hex_e4.hex_42.Thm_Ad3_GA_CtvP_setIntegral_uS
-- name    : Ad3.GA.CtvP.setIntegral_uS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:41.724198+00:00
-- url     : https://prove2.me/theorems/e4427ece-3632-5f2c-b1ec-57e1f300155a
-- title:
--   Ctv P: set Integral u S
-- statement:
--   The Ctv P construction uses the set Integral u S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/InverseLowerLeftNeZero.lean#L40-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/InverseLowerLeftNeZero.lean#L40-L53

import Definitions.hex_73.hex_a3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_HeisenbergLowerCommuteMiddle
import Definitions.hex_17.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_InverseLowerLeftNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing
open Ad3 Ad3.GA Ad3.GA.CtvP
open Ad3.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap ℚ 𝔸[ℚ]

theorem Ad3.GA.CtvP.setIntegral_uS {V : Submodule ℂ (G3 → ℂ)} (hV : WhA V) (hC : ContW) (hM : MajU)
    {W : G3 → ℂ} (hW : W ∈ V) {ι : Type} [Fintype ι] {h : (ι → 𝔸[ℚ]) → G3} (hh : Continuous h)
    {χ : (ι → 𝔸[ℚ]) → ℂ} (hχ : Continuous χ) (hχ1 : ∀ y, ‖χ y‖ = 1) (g : G3) :
    ∫ y in vecDomain ℚ ι, uS W (h y * g) * χ y ∂vecMeasure ℚ ι =
      ∑' q : NQ, ∫ y in vecDomain ℚ ι, W (dia (e1 q.out) * (h y * g)) * χ y ∂vecMeasure ℚ ι := by sorry
