-- Prove2me | Theorems.hex_e1.hex_93.Thm_GroundTheory_Automorphic_Spherical_lamS_apply
-- name    : GroundTheory.Automorphic.Spherical.lamS_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:27:32.187153+00:00
-- url     : https://prove2.me/theorems/e1933a0a-d811-5239-9b8f-29e034b1a40a
-- title:
--   Spherical: lam S apply
-- statement:
--   The Spherical construction uses the lam S apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L29-L29

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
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
open Finset
variable {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.lamS_apply (S : Finset (Fin n)) (i : Fin n) : lamS S i = if i ∈ S then 1 else 0 := by sorry
