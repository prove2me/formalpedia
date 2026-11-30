-- Prove2me | Theorems.hex_f9.hex_41.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_term_tail_55c7e265dc52
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_term_tail_55c7e265dc52
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:15:31.503782+00:00
-- url     : https://prove2.me/theorems/f941ecc7-9a06-5b32-9c12-191fdfe6e5cb
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number term tail 55c7e265dc52: P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number term tail 55c7e265dc52
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number term tail 55c7e265dc52 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number term tail 55c7e265dc52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L132-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L132-L162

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_term_tail_55c7e265dc52 {N r : ℕ} (i : Fin N) (μ : Fin N →₀ ℕ) (ν : Fin (N + r) →₀ ℕ)
    (hc : ∀ j, ν (Fin.castAdd r j) = μ j) (hn : ∀ j, ν (Fin.natAdd N j) = 1) :
    term (Fin.castAdd r i) ν =
      rename (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (term i μ) *
        ∏ j : Fin r, X (Sum.inl (Fin.natAdd N j)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«plainPairNumber».«term_tail» := P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_term_tail_55c7e265dc52
