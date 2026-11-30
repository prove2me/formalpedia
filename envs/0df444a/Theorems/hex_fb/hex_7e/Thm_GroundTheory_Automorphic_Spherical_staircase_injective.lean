-- Prove2me | Theorems.hex_fb.hex_7e.Thm_GroundTheory_Automorphic_Spherical_staircase_injective
-- name    : GroundTheory.Automorphic.Spherical.staircase_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:31:53.922886+00:00
-- url     : https://prove2.me/theorems/fb7e3b5d-889d-597a-b86e-cb943eeacc3d
-- title:
--   Spherical: staircase injective
-- statement:
--   The Spherical construction uses the staircase injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L113-L116

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open AddMonoidAlgebra Finset
variable {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.staircase_injective : Function.Injective (staircase n) := by sorry
