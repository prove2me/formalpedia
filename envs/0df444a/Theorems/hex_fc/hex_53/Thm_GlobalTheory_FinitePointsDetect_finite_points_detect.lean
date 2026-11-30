-- Prove2me | Theorems.hex_fc.hex_53.Thm_GlobalTheory_FinitePointsDetect_finite_points_detect
-- name    : GlobalTheory.FinitePointsDetect.finite_points_detect
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:00:04.445667+00:00
-- url     : https://prove2.me/theorems/fc5360fb-04f2-5966-af3c-d37dd4d3529b
-- title:
--   Finite Points Detect: finite points detect
-- statement:
--   The Finite Points Detect construction uses the finite points detect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FinitePointsDetect.lean#L5-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FinitePointsDetect.lean#L5-L32

import Mathlib
import Definitions.hex_71.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinitePointsDetect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FinitePointsDetect

theorem GlobalTheory.FinitePointsDetect.finite_points_detect : ∀ {X : Type} (W : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ ↥W],
    ∃ (s : Finset X), ∀ (v : ↥W), (∀ x ∈ s, (↑v : X → ℂ) x = (0 : ℂ)) → v = (0 : ↥W) := by sorry
