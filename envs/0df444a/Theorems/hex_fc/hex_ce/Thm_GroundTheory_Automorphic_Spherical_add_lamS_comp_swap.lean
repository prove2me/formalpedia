-- Prove2me | Theorems.hex_fc.hex_ce.Thm_GroundTheory_Automorphic_Spherical_add_lamS_comp_swap
-- name    : GroundTheory.Automorphic.Spherical.add_lamS_comp_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:27:23.456772+00:00
-- url     : https://prove2.me/theorems/fcce8dd8-3327-5289-bb16-777397202c71
-- title:
--   Spherical: add lam S comp swap
-- statement:
--   The Spherical construction uses the add lam S comp swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L48-L58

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

theorem GroundTheory.Automorphic.Spherical.add_lamS_comp_swap {l : Fin n → ℤ} {i j : Fin n} (hlij : l i = l j) (S : Finset (Fin n)) :
    (l + lamS S) ∘ Equiv.swap i j = l + lamS (S.map (Equiv.swap i j).toEmbedding) := by sorry
