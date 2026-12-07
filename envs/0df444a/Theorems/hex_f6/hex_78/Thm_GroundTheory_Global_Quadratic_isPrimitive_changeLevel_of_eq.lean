-- Prove2me | Theorems.hex_f6.hex_78.Thm_GroundTheory_Global_Quadratic_isPrimitive_changeLevel_of_eq
-- name    : GroundTheory.Global.Quadratic.isPrimitive_changeLevel_of_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:04:37.524835+00:00
-- url     : https://prove2.me/theorems/f678dc7b-b88d-5c1e-ab25-c18123dcf536
-- title:
--   Quadratic: is Primitive change Level of eq
-- statement:
--   The Quadratic construction uses the is Primitive change Level of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticConductor.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticConductor.lean#L114-L117

import Mathlib
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
import Definitions.hex_f6.hex_1f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticHurwitzZero
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Definitions.hex_90.hex_b4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module GroundTheory.LocalField NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
variable {N M : ℕ} (h : N = M) (χ : DirichletCharacter ℂ N)

theorem GroundTheory.Global.Quadratic.isPrimitive_changeLevel_of_eq (hχ : χ.IsPrimitive) :
    (DirichletCharacter.changeLevel (dvd_of_eq h) χ).IsPrimitive := by sorry
