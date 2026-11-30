-- Prove2me | Theorems.hex_e7.hex_94.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_term_tail_f883aa284771
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_term_tail_f883aa284771
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:41:56.458889+00:00
-- url     : https://prove2.me/theorems/e79459d6-9ec4-518c-a2f0-fe4206c82087
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number term tail f883aa284771: P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number term tail f883aa284771
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number term tail f883aa284771 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number term tail f883aa284771 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPolyPairNum.lean#L28-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPolyPairNum.lean#L28-L58

import Mathlib
import Definitions.hex_60.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitMore
import Definitions.hex_c9.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPairNum
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
import Theorems.hex_d6.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_eq_sum_ea3335a284c6
import Theorems.hex_f9.hex_41.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_term_tail_55c7e265dc52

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
open GroundTheory.Heights₂.Heights.NumbersDVR.plainPolynomialPairNumber
open plainPairNumber (term rename_divDiff_eq_sum)

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_term_tail_f883aa284771 {N q : ℕ} (i : Fin N) (μ : Fin N →₀ ℕ) (t : Fin q →₀ ℕ) (ν : Fin (N + q) →₀ ℕ)
    (hc : ∀ j, ν (Fin.castAdd q j) = μ j) (hn : ∀ j, ν (Fin.natAdd N j) = t j) :
    term (Fin.castAdd q i) ν =
      rename (Sum.map (Fin.castAdd q) (Fin.castAdd q)) (term i μ) *
        ∏ j : Fin q, X (Sum.inl (Fin.natAdd N j)) ^ t j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«plainPolynomialPairNumber».«term_tail» := P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_term_tail_f883aa284771
