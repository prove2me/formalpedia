-- Prove2me | Theorems.hex_e6.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_ClearsDen_mul_left_c2d720598446
-- name    : P2M_GroundTheory_Heights__Heights_ClearsDen_mul_left_c2d720598446
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:40:23.717251+00:00
-- url     : https://prove2.me/theorems/e66de788-5517-4272-a08c-9cd9a27a2b42
-- title:
--   P2 M Ground Theory Heights  Heights Clears Den mul left c2d720598446: P2 M Ground Theory Heights  Heights Clears Den mul left c2d720598446
-- statement:
--   The P2 M Ground Theory Heights  Heights Clears Den mul left c2d720598446 construction uses the P2 M Ground Theory Heights  Heights Clears Den mul left c2d720598446 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseIntegral.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseIntegral.lean#L73-L77

import Mathlib
import Definitions.hex_d1.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ClearsDen_mul_left_c2d720598446 {s : ℕ} {d : ℕ} {q : MvPolynomial (Fin s) ℚ} (h : ClearsDen d q) (e : ℕ) :
    ClearsDen (e * d) q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ClearsDen».«mul_left» := P2M_GroundTheory_Heights__Heights_ClearsDen_mul_left_c2d720598446
