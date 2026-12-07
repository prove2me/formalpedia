-- Prove2me | Theorems.hex_ec.hex_87.Thm_GroundTheory_Global_Quadratic_intCast_mem_iff
-- name    : GroundTheory.Global.Quadratic.intCast_mem_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:28.150286+00:00
-- url     : https://prove2.me/theorems/ec87615d-0f0b-51d8-822b-9e38b5bc95c3
-- title:
--   Quadratic: int Cast mem iff
-- statement:
--   The Quadratic construction uses the int Cast mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L110-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L110-L117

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
open RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
omit [Algebra.IsQuadraticExtension ℚ K]

theorem GroundTheory.Global.Quadratic.intCast_mem_iff (n : ℤ) : (n : 𝓞 K) ∈ w.asIdeal ↔ (prime v : ℤ) ∣ n := by sorry
