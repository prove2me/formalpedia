-- Prove2me | Theorems.hex_fb.hex_26.Thm_GlobalTheory_starProjection_inf_orthogonal_eq_sub
-- name    : GlobalTheory.starProjection_inf_orthogonal_eq_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:42:16.849806+00:00
-- url     : https://prove2.me/theorems/fb262005-c363-43ca-9fe4-a89c8e1725c8
-- title:
--   Global Theory: star Projection inf orthogonal eq sub
-- statement:
--   The Global Theory construction uses the star Projection inf orthogonal eq sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StarProjectionInfOrthogonalEqOfMemOrthogonal.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StarProjectionInfOrthogonalEqOfMemOrthogonal.lean#L8-L17

import Mathlib
import Definitions.hex_46.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarProjectionInfOrthogonalEqOfMemOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped InnerProductSpace
open GlobalTheory

theorem GlobalTheory.starProjection_inf_orthogonal_eq_sub {n : ℕ}
    (A A' : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (h : A' ≤ A) (y : EuclideanSpace ℂ (Fin n))
    (hy : y ∈ A) : (A ⊓ A'ᗮ).starProjection y = y - A'.starProjection y := by sorry
