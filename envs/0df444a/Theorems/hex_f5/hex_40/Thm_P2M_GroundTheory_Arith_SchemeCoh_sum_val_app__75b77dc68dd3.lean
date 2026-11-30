-- Prove2me | Theorems.hex_f5.hex_40.Thm_P2M_GroundTheory_Arith_SchemeCoh_sum_val_app__75b77dc68dd3
-- name    : P2M_GroundTheory_Arith_SchemeCoh_sum_val_app__75b77dc68dd3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:40:06.728619+00:00
-- url     : https://prove2.me/theorems/f5401f0e-79f3-40f4-92e3-5409f0a0fec9
-- title:
--   P2 M Ground Theory Arith Scheme Coh sum val app  75b77dc68dd3: P2 M Ground Theory Arith Scheme Coh sum val app  75b77dc68dd3
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh sum val app  75b77dc68dd3 construction uses the P2 M Ground Theory Arith Scheme Coh sum val app  75b77dc68dd3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean#L95-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean#L95-L103

import Mathlib
import Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
variable {X Y : Scheme.{u}}
variable (i : X ⟶ Y)
attribute [local instance] Abelian.hasFiniteBiproducts
variable {Y : Scheme.{u}}

theorem P2M_GroundTheory_Arith_SchemeCoh_sum_val_app__75b77dc68dd3 {M N : SheafOfModules.{u} Y.ringCatSheaf} {κ : Type*} (s : Finset κ)
    (f : κ → (M ⟶ N)) (W : Y.Opens) (x : M.val.obj (op W)) :
    (∑ k ∈ s, f k).val.app (op W) x = ∑ k ∈ s, (f k).val.app (op W) x := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«sum_val_app'» := P2M_GroundTheory_Arith_SchemeCoh_sum_val_app__75b77dc68dd3
