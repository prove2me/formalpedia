-- Prove2me | Theorems.hex_e3.hex_06.Thm_GroundTheory_Automorphic_Spherical_altQuot_mul_of_symm
-- name    : GroundTheory.Automorphic.Spherical.altQuot_mul_of_symm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:31:53.92315+00:00
-- url     : https://prove2.me/theorems/e306f918-2bee-52b1-9399-707458a7110e
-- title:
--   Spherical: alt Quot mul of symm
-- statement:
--   The Spherical construction uses the alt Quot mul of symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L311-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L311-L315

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

theorem GroundTheory.Automorphic.Spherical.altQuot_mul_of_symm {q : LaurentRing n} (hq : ∀ σ, permAct σ q = q) (p : LaurentRing n) :
    altQuot (q * p) = q * altQuot p := by sorry
