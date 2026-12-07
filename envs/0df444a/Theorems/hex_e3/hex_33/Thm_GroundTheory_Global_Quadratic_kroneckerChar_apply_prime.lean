-- Prove2me | Theorems.hex_e3.hex_33.Thm_GroundTheory_Global_Quadratic_kroneckerChar_apply_prime
-- name    : GroundTheory.Global.Quadratic.kroneckerChar_apply_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:05:37.626958+00:00
-- url     : https://prove2.me/theorems/e3337d86-4249-50b7-ac12-a762dca25885
-- title:
--   Quadratic: kronecker Char apply prime
-- statement:
--   The Quadratic construction uses the kronecker Char apply prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticConductor.lean#L164-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticConductor.lean#L164-L166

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

theorem GroundTheory.Global.Quadratic.kroneckerChar_apply_prime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    kroneckerChar K p = (legendreSym p (discr K) : ℂ) := by sorry
