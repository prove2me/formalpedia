-- Prove2me | Theorems.hex_ea.hex_0f.Thm_GroundTheory_Automorphic_Spherical_exists_perm_of_map_eq
-- name    : GroundTheory.Automorphic.Spherical.exists_perm_of_map_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:32:56.016746+00:00
-- url     : https://prove2.me/theorems/ea0f9a4b-ebd9-51bc-9af8-b5fb43ab7bcb
-- title:
--   Spherical: exists perm of map eq
-- statement:
--   The Spherical construction uses the exists perm of map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L32-L36

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Theorems.hex_ee.hex_bf.Thm_UpperTheory_Reformulated_B_Yoa3_exists_perm_of_map_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra HeckeAlgebraLevel AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.exists_perm_of_map_eq {z z' : Fin n → ℂˣ}
    (h : Multiset.map (fun i => (z i : ℂ)) Finset.univ.val =
      Multiset.map (fun i => (z' i : ℂ)) Finset.univ.val) :
    ∃ σ : Equiv.Perm (Fin n), z' = z ∘ σ := by sorry
