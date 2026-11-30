-- Prove2me | Theorems.hex_ee.hex_e2.Thm_GroundTheory_Arith_SchemeCoh_PrimeDivisor_valuation_le_exp_iff
-- name    : GroundTheory.Arith.SchemeCoh.PrimeDivisor.valuation_le_exp_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:22:04.134794+00:00
-- url     : https://prove2.me/theorems/eee2b09f-8dc9-4c87-8575-63cd9c882a26
-- title:
--   Prime Divisor: valuation le exp iff
-- statement:
--   The Prime Divisor construction uses the valuation le exp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorSheaf.lean#L163-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorSheaf.lean#L163-L167

import Mathlib
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
import Definitions.hex_21.hex_85.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheaf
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]

theorem GroundTheory.Arith.SchemeCoh.PrimeDivisor.valuation_le_exp_iff (Z : PrimeDivisor X) {f : X.functionField} (hf : f ≠ 0)
    (n : ℤ) : Z.valuation f ≤ WithZero.exp n ↔ -n ≤ Z.ord f := by sorry
