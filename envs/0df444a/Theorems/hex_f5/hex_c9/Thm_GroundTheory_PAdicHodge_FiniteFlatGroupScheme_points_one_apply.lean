-- Prove2me | Theorems.hex_f5.hex_c9.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_points_one_apply
-- name    : GroundTheory.PAdicHodge.FiniteFlatGroupScheme.points_one_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:48:21.176473+00:00
-- url     : https://prove2.me/theorems/f5c9a0b6-c01a-5158-8f34-c29a7a10d9f2
-- title:
--   Finite Flat Group Scheme: points one apply
-- statement:
--   The Finite Flat Group Scheme construction uses the points one apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FiniteFlat.lean#L122-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FiniteFlat.lean#L122-L123

import Mathlib
import Definitions.hex_ba.hex_7b.Def_GroundTheory_PAdicHodge_FiniteFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
noncomputable section
open Coalgebra Bialgebra HopfAlgebra WithConv CategoryTheory Algebra.TensorProduct
universe u v w w'
open GroundTheory.PAdicHodge.FiniteFlatGroupScheme
attribute [instance] commRing hopfAlgebra isCocomm finite projective
variable {R : Type u} [CommRing R]
variable (G : FiniteFlatGroupScheme.{u, v} R)
variable {A : Type w} {B : Type w'} {C : Type*} [CommRing A] [Algebra R A] [CommRing B]
  [Algebra R B] [CommRing C] [Algebra R C]

theorem GroundTheory.PAdicHodge.FiniteFlatGroupScheme.points_one_apply (h : G.H) :
    (1 : G.Points A) h = algebraMap R A (counit h) := by sorry
