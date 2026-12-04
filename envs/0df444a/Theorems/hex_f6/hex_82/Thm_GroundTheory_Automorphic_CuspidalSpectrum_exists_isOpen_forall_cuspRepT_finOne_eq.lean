-- Prove2me | Theorems.hex_f6.hex_82.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_isOpen_forall_cuspRepT_finOne_eq
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.exists_isOpen_forall_cuspRepT_finOne_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:34:17.720487+00:00
-- url     : https://prove2.me/theorems/f682fa0f-a1aa-54ef-a8b8-05809796f30f
-- title:
--   Cuspidal Spectrum: exists is Open forall cusp Rep T fin One eq
-- statement:
--   The Cuspidal Spectrum construction uses the exists is Open forall cusp Rep T fin One eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsIsOpenForallCuspRepTFinOneEq.lean#L63-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsIsOpenForallCuspRepTFinOneEq.lean#L63-L78

import Mathlib
import Definitions.hex_61.hex_5d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContRep
import Definitions.hex_19.hex_e9.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_FixedOpen
import Definitions.hex_bb.hex_6e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsIsOpenForallCuspRepTFinOneEq
import Theorems.hex_71.hex_28.Thm_GroundTheory_Automorphic_Reduction_maxCompact_le_normOneGL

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
set_option maxHeartbeats 1000000

theorem GroundTheory.Automorphic.CuspidalSpectrum.exists_isOpen_forall_cuspRepT_finOne_eq (v : CuspL2 μ)
    (hv : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k :
      (Reduction.maxCompact : Subgroup (AdelicGLn.AdelicGL K n)) =>
        cuspRepT μ ⟨k, Reduction.maxCompact_le_normOneGL k.2⟩ v))) :
    ∃ U : Subgroup (AdelicGLn.integralFiniteGL K n),
      IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)) ∧ ∀ u ∈ U, cuspRepT μ (finOne K n u) v = v := by sorry
