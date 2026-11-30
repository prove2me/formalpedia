-- Prove2me | Theorems.hex_ea.hex_76.Thm_GroundTheory_Global_map_aeval_of_comp
-- name    : GroundTheory.Global.map_aeval_of_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:38:12.18516+00:00
-- url     : https://prove2.me/theorems/ea763967-b527-5e4b-bc3b-cf13bfc6ed1c
-- title:
--   Global: map aeval of comp
-- statement:
--   The Global construction uses the map aeval of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeField.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeField.lean#L13-L20

import Mathlib
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u

theorem GroundTheory.Global.map_aeval_of_comp {A B K K' : Type*} [CommRing A] [CommRing B] [CommRing K]
    [CommRing K'] [Algebra A K] [Algebra B K'] (f : K →+* K') (τ : A →+* B)
    (h : ∀ a, f (algebraMap A K a) = algebraMap B K' (τ a)) (p : A[X]) (z : K) :
    f (aeval z p) = aeval (f z) (p.map τ) := by sorry
