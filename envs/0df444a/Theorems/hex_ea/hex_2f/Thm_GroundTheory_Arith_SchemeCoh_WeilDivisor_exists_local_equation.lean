-- Prove2me | Theorems.hex_ea.hex_2f.Thm_GroundTheory_Arith_SchemeCoh_WeilDivisor_exists_local_equation
-- name    : GroundTheory.Arith.SchemeCoh.WeilDivisor.exists_local_equation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:21:27.721418+00:00
-- url     : https://prove2.me/theorems/ea2fe962-395e-4b0b-8f06-aea8ea1ab5bd
-- title:
--   Weil Divisor: exists local equation
-- statement:
--   The Weil Divisor construction uses the exists local equation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L292-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L292-L356

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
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
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsNoetherian X] [IsLocallyFactorial X]

theorem GroundTheory.Arith.SchemeCoh.WeilDivisor.exists_local_equation (D : WeilDivisor X) (x : X) :
    ∃ (V : X.Opens) (g : (X.functionField)ˣ), x ∈ V ∧
      ∀ Z : PrimeDivisor X, Z.point ∈ V → principalDivisor (Additive.ofMul g) Z = D Z := by sorry
