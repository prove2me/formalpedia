-- Prove2me | Theorems.hex_e0.hex_ab.Thm_GroundTheory_Automorphic_Spherical_esymmL_mul_altQuot
-- name    : GroundTheory.Automorphic.Spherical.esymmL_mul_altQuot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:31:50.40121+00:00
-- url     : https://prove2.me/theorems/e0abde0c-c345-5bc6-9447-96b2f65d2ff6
-- title:
--   Spherical: esymm L mul alt Quot
-- statement:
--   The Spherical construction uses the esymm L mul alt Quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L353-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L353-L357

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

theorem GroundTheory.Automorphic.Spherical.esymmL_mul_altQuot (r : ℕ) (l : Fin n → ℤ) (g : LaurentRing n) :
    esymmL n r * altQuot (monomial l * g) = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      altQuot (monomial (l + lamS S) * g) := by sorry
