-- Prove2me | Theorems.hex_df.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_hasFDerivAt_coordDiv_24deb6ec107a
-- name    : P2M_GroundTheory_Heights__Heights_hasFDerivAt_coordDiv_24deb6ec107a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:28:58.090622+00:00
-- url     : https://prove2.me/theorems/df4f0bce-3f39-5990-a3f2-7bdb96781e1c
-- title:
--   P2 M Ground Theory Heights  Heights has FDeriv At coord Div 24deb6ec107a: P2 M Ground Theory Heights  Heights has FDeriv At coord Div 24deb6ec107a
-- statement:
--   The P2 M Ground Theory Heights  Heights has FDeriv At coord Div 24deb6ec107a construction uses the P2 M Ground Theory Heights  Heights has FDeriv At coord Div 24deb6ec107a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L82-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L82-L90

import Mathlib
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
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
open scoped ContDiff ComplexConjugate Matrix ComplexOrder
open Topology Set
noncomputable section
variable {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_hasFDerivAt_coordDiv_24deb6ec107a (k : Fin N) (z : Fin N → ℂ) :
    HasFDerivAt (fun u : Fin N → ℂ => (1 + normSqSum u)⁻¹ • u k)
      ((1 + normSqSum z)⁻¹ • (ContinuousLinearMap.proj k : (Fin N → ℂ) →L[ℝ] ℂ) +
        ((-((1 + normSqSum z) ^ 2)⁻¹) • dNormSqSum z).smulRight (z k)) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«hasFDerivAt_coordDiv» := P2M_GroundTheory_Heights__Heights_hasFDerivAt_coordDiv_24deb6ec107a
