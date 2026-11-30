-- Prove2me | Theorems.hex_f9.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_eq_sum_of_subset_cb6d1bfab5f5
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_eq_sum_of_subset_cb6d1bfab5f5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:16:52.572326+00:00
-- url     : https://prove2.me/theorems/f93eeb0d-65e7-46af-bada-46dcea74b3bf
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class Num eq sum of subset cb6d1bfab5f5: P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class Num eq sum of subset
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class Num eq sum of subset cb6d1bfab5f5 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number class Num eq sum of subset cb6d1bfab5f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L40-L45

import Mathlib
import Definitions.hex_87.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitTer
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_c9.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPairNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.plainPairNumber
variable {K : Type} [DecidableEq K] {ι : K → Type}
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_eq_sum_of_subset_cb6d1bfab5f5 {σ : Type*} (cls : σ → K → ℤ) (H : MvPolynomial σ ℤ)
    (Q : List (K → ℤ)) (W : Ideal (MRing ι O)) {S : Finset (σ →₀ ℕ)} (hS : H.support ⊆ S) :
    classNum cls H Q W = ∑ μ ∈ S, H.coeff μ * vNumL W (classList cls μ ++ Q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«plainPairNumber».«classNum_eq_sum_of_subset» := P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_eq_sum_of_subset_cb6d1bfab5f5
