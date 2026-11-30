-- Prove2me | Theorems.hex_e4.hex_c0.Thm_GroundTheory_Arith_SchemeCoh_sections_val_eq_resF
-- name    : GroundTheory.Arith.SchemeCoh.sections_val_eq_resF
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:30:34.461404+00:00
-- url     : https://prove2.me/theorems/e4c0705c-7807-57a1-b50f-f6ad90ef4d93
-- title:
--   Scheme Coh: sections val eq res F
-- statement:
--   The Scheme Coh construction uses the sections val eq res F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean#L116-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean#L116-L118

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

theorem GroundTheory.Arith.SchemeCoh.sections_val_eq_resF (F : Y.Modules) (s : F.sections) (W : Y.Opens) :
    (show Γ(F, W) from s.val (op W)) = resF F (le_top : W ≤ ⊤) (show Γ(F, ⊤) from s.val (op ⊤)) := by sorry
