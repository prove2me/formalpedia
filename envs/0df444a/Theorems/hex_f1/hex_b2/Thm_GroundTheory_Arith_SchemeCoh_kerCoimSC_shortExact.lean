-- Prove2me | Theorems.hex_f1.hex_b2.Thm_GroundTheory_Arith_SchemeCoh_kerCoimSC_shortExact
-- name    : GroundTheory.Arith.SchemeCoh.kerCoimSC_shortExact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:19:12.859246+00:00
-- url     : https://prove2.me/theorems/f1b26a23-adfa-5214-ba2d-cbbd66416e8f
-- title:
--   Scheme Coh: ker Coim SC short Exact
-- statement:
--   The Scheme Coh construction uses the ker Coim SC short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/CokernelCoherent.lean#L131-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/CokernelCoherent.lean#L131-L134

import Mathlib
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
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
variable {C : Type*} [Category C] [Abelian C] {P Q : C} (α : P ⟶ Q)

theorem GroundTheory.Arith.SchemeCoh.kerCoimSC_shortExact : (kerCoimSC α).ShortExact := by sorry
