-- Prove2me | Theorems.hex_ff.hex_3a.Thm_UpperTheory_finiteDimensional_hodgeCohomology_of_smooth_proj
-- name    : UpperTheory.finiteDimensional_hodgeCohomology_of_smooth_proj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:32:08.697122+00:00
-- url     : https://prove2.me/theorems/ff3a33c3-6b2b-5c81-8eda-5376fa24ec36
-- title:
--   Upper Theory: finite Dimensional hodge Cohomology of smooth proj
-- statement:
--   The Upper Theory construction uses the finite Dimensional hodge Cohomology of smooth proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FiniteDimensionalHodgeCohomologyOfSmoothProj.lean#L44-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FiniteDimensionalHodgeCohomologyOfSmoothProj.lean#L44-L59

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_d0.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
import Definitions.hex_46.hex_9f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteDimensionalHodgeCohomologyOfSmoothProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh
set_option maxSynthPendingDepth 1
noncomputable section

theorem UpperTheory.finiteDimensional_hodgeCohomology_of_smooth_proj :
    ∀ (Z : Scheme.{0}) [IsIntegral Z] (s : Z ⟶ Sp ℂ) (d : ℕ) [SmoothOfRelativeDimension d s], IsProjOver s → ∀ a b : ℕ, FiniteDimensional ℂ (hodgeH s a b) := by sorry
