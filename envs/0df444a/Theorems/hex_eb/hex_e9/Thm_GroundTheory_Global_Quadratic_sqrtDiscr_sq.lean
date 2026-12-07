-- Prove2me | Theorems.hex_eb.hex_e9.Thm_GroundTheory_Global_Quadratic_sqrtDiscr_sq
-- name    : GroundTheory.Global.Quadratic.sqrtDiscr_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:28.870593+00:00
-- url     : https://prove2.me/theorems/ebe9aed3-458c-5488-9b5d-5af44bfb6f91
-- title:
--   Quadratic: sqrt Discr sq
-- statement:
--   The Quadratic construction uses the sqrt Discr sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L54-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L54-L68

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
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
open NumberField IsDedekindDomain Module
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem GroundTheory.Global.Quadratic.sqrtDiscr_sq : (sqrtDiscr K : K) ^ 2 = (discr K : K) := by sorry
