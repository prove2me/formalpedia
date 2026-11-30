-- Prove2me | Theorems.hex_ec.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_exists_iso_divisorSheaf
-- name    : GroundTheory.Arith.SchemeCoh.exists_iso_divisorSheaf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:30:15.112903+00:00
-- url     : https://prove2.me/theorems/eca7424d-5a7d-466f-bdcd-dfeabf6148a6
-- title:
--   Scheme Coh: exists iso divisor Sheaf
-- statement:
--   The Scheme Coh construction uses the exists iso divisor Sheaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorInvertible.lean#L352-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorInvertible.lean#L352-L354

import Mathlib
import Definitions.hex_57.hex_97.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorTensor
import Definitions.hex_05.hex_82.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorInvertible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MonoidalCategory
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X]
  {P : PMod X} {U₀ : X.Opens} {s₀ : P.obj (op U₀)} (hs₀ : IsBasisOn P U₀ s₀) [Nonempty U₀]
variable {L : X.Modules} (hL : IsInvertibleSheaf L)
variable [IsNoetherian X] [IsLocallyFactorial X]

theorem GroundTheory.Arith.SchemeCoh.exists_iso_divisorSheaf (hL : IsInvertibleSheaf L) :
    ∃ D : WeilDivisor X, Nonempty (L ≅ divisorSheaf D) := by sorry
