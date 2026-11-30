-- Prove2me | Theorems.hex_fc.hex_52.Thm_GroundTheory_Arith_SchemeCoh_H_eq_zero_of_isZero
-- name    : GroundTheory.Arith.SchemeCoh.H_eq_zero_of_isZero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:12:27.574012+00:00
-- url     : https://prove2.me/theorems/fc521a69-7601-5b1f-8fa8-588d776e6a42
-- title:
--   Scheme Coh: H eq zero of is Zero
-- statement:
--   The Scheme Coh construction uses the H eq zero of is Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/SupportMore.lean#L113-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/SupportMore.lean#L113-L118

import Mathlib
import Definitions.hex_6d.hex_b2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Support
import Definitions.hex_d7.hex_a6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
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
open scoped ZeroObject
universe w' u
noncomputable section
variable {X : Scheme.{u}}
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]

theorem GroundTheory.Arith.SchemeCoh.H_eq_zero_of_isZero {F : X.Modules} (hF : IsZero F) {p : ℕ}
    (x : Sheaf.H.{w'} (modulesAb F) p) : x = 0 := by sorry
