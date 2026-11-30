-- Prove2me | Theorems.hex_f9.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_nonempty_divisorSheaf_iso_iff
-- name    : GroundTheory.Arith.SchemeCoh.nonempty_divisorSheaf_iso_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:46:10.624849+00:00
-- url     : https://prove2.me/theorems/f9a7ec16-417a-4376-9c6a-7f92bb344142
-- title:
--   Scheme Coh: nonempty divisor Sheaf iso iff
-- statement:
--   The Scheme Coh construction uses the nonempty divisor Sheaf iso iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorSheafIso.lean#L301-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorSheafIso.lean#L301-L308

import Mathlib
import Definitions.hex_21.hex_85.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheaf
import Definitions.hex_53.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheafIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsNoetherian X] [IsLocallyFactorial X]

theorem GroundTheory.Arith.SchemeCoh.nonempty_divisorSheaf_iso_iff (D E : WeilDivisor X) :
    Nonempty (divisorSheaf D ≅ divisorSheaf E) ↔ D - E ∈ principalDivisors X := by sorry
