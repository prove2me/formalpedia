-- Prove2me | Theorems.hex_e3.hex_8c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_toLp
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.norm_toLp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:34:33.47149+00:00
-- url     : https://prove2.me/theorems/e38ceb4f-458b-579f-9d57-9a14fa090a78
-- title:
--   Cuspidal Spectrum: norm to Lp
-- statement:
--   The Cuspidal Spectrum construction uses the norm to Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsIsOpenForallCuspRepTFinOneEq.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsIsOpenForallCuspRepTFinOneEq.lean#L36-L36

import Mathlib
import Definitions.hex_61.hex_5d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContRep
import Definitions.hex_19.hex_e9.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_FixedOpen
import Definitions.hex_bb.hex_6e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsIsOpenForallCuspRepTFinOneEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.CuspidalSpectrum.norm_toLp (v : CuspL2 μ) : ‖toLp μ v‖ = ‖v‖ := by sorry
