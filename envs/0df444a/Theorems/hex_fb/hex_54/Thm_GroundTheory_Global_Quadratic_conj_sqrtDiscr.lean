-- Prove2me | Theorems.hex_fb.hex_54.Thm_GroundTheory_Global_Quadratic_conj_sqrtDiscr
-- name    : GroundTheory.Global.Quadratic.conj_sqrtDiscr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:31.056159+00:00
-- url     : https://prove2.me/theorems/fb54f756-44d9-5caf-9fed-eb18b26a3ae7
-- title:
--   Quadratic: conj sqrt Discr
-- statement:
--   The Quadratic construction uses the conj sqrt Discr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L70-L75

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

theorem GroundTheory.Global.Quadratic.conj_sqrtDiscr : conjRing K (sqrtDiscr K) = -sqrtDiscr K := by sorry
