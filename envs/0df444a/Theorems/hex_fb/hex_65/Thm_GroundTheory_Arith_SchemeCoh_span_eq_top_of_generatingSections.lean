-- Prove2me | Theorems.hex_fb.hex_65.Thm_GroundTheory_Arith_SchemeCoh_span_eq_top_of_generatingSections
-- name    : GroundTheory.Arith.SchemeCoh.span_eq_top_of_generatingSections
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:31:48.552965+00:00
-- url     : https://prove2.me/theorems/fb655108-b95e-4b4b-ba66-ac650066c2b1
-- title:
--   Scheme Coh: span eq top of generating Sections
-- statement:
--   The Scheme Coh construction uses the span eq top of generating Sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean#L120-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean#L120-L195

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

theorem GroundTheory.Arith.SchemeCoh.span_eq_top_of_generatingSections (G : Y.Modules) [G.IsQuasicoherent]
    (σ : G.GeneratingSections) [σ.IsFiniteType] {V : Y.Opens} (hV : IsAffineOpen V) :
    Submodule.span Γ(Y, V) (Set.range fun k => resF G (le_top : V ≤ ⊤)
      (show Γ(G, ⊤) from (σ.s k).val (op ⊤))) = ⊤ := by sorry
