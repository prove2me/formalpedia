-- Prove2me | Theorems.hex_e2.hex_30.Thm_Ad3_K_GA_CtvP_intU
-- name    : Ad3.K.GA.CtvP.intU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:09:36.155828+00:00
-- url     : https://prove2.me/theorems/e230bf5e-691c-5c50-86f7-917236f422fc
-- title:
--   Ctv P: int U
-- statement:
--   The Ctv P construction uses the int U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/InverseLowerLeftNeZero.lean#L282-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/InverseLowerLeftNeZero.lean#L282-L308

import Definitions.hex_05.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_HeisenbergLowerCommuteMiddle
import Definitions.hex_e3.hex_d5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_InverseLowerLeftNeZero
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
open scoped NumberField.AdeleRing Classical
open Ad3 Ad3.K Ad3.K.GA Ad3.K.GA.CtvP
variable {K : Type} [Field K] [NumberField K]
open Ad3.K.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap K 𝔸[K]

theorem Ad3.K.GA.CtvP.intU {V : Submodule ℂ (G3K K → ℂ)} (hV : WhAK V) (hC : ContW K) {W : G3K K → ℂ} (hW : W ∈ V)
    {ξ : Fin 2 → K} (hξ1 : ξ 1 ≠ 0) (g : G3K K) (γ : GL (Fin 2) K) :
    ∫ y in vecDomain K (Fin 3), W (diaK (e1 K γ) * (lowM (y 0) * uni 0 (y 1) (y 2) * g)) * chiH ξ y
      ∂vecMeasure K (Fin 3) =
      if γ.val 1 1 = 0 ∧ γ.val 1 0 = ξ 1 ∧ γ.val 0 1 = ξ 0 * ξ 1 then W (diaK (e1 K γ) * g) else 0 := by sorry
