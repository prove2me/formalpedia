-- Prove2me | Theorems.hex_f2.hex_c9.Thm_GroundTheory_Automorphic_Spherical_altQuot_sub_smul
-- name    : GroundTheory.Automorphic.Spherical.altQuot_sub_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:31:58.030826+00:00
-- url     : https://prove2.me/theorems/f2c95ae0-7f76-551c-9d76-a1e7f326f7be
-- title:
--   Spherical: alt Quot sub smul
-- statement:
--   The Spherical construction uses the alt Quot sub smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L391-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L391-L393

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

theorem GroundTheory.Automorphic.Spherical.altQuot_sub_smul (t : ℂ) (p q : LaurentRing n) :
    altQuot (p - t • q) = altQuot p - t • altQuot q := by sorry
