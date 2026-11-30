-- Prove2me | Theorems.hex_fe.hex_2a.Thm_GroundTheory_Arith_SchemeCoh_exists_generatingSections_of_iso
-- name    : GroundTheory.Arith.SchemeCoh.exists_generatingSections_of_iso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:47:17.374843+00:00
-- url     : https://prove2.me/theorems/fe2a2a87-6517-5d60-8985-97e21f310a5e
-- title:
--   Scheme Coh: exists generating Sections of iso
-- statement:
--   The Scheme Coh construction uses the exists generating Sections of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/Generation.lean#L100-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/Generation.lean#L100-L106

import Mathlib
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}

theorem GroundTheory.Arith.SchemeCoh.exists_generatingSections_of_iso {F G : X.Modules} (e : F ≅ G)
    (h : ∃ σ : F.GeneratingSections, σ.IsFiniteType) :
    ∃ σ : G.GeneratingSections, σ.IsFiniteType := by sorry
