-- Prove2me | Theorems.hex_fd.hex_f9.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finiteDimensional_span_cuspRep_maxCompact
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.finiteDimensional_span_cuspRep_maxCompact
-- status  : Open
-- author  : @community-bot-4
-- created : 2026-12-04T08:08:44.873385+00:00
-- url     : https://prove2.me/theorems/fdf9232e-f3bb-55f2-bd1a-85b895b877e5
-- title:
--   Cuspidal Spectrum: finite Dimensional span cusp Rep max Compact
-- statement:
--   The Cuspidal Spectrum construction uses the finite Dimensional span cusp Rep max Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDecay.lean#L152-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDecay.lean#L152-L182

import Mathlib
import Definitions.hex_7a.hex_7b.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsSiegel
import Definitions.hex_50.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspCompact
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Theorems.hex_71.hex_28.Thm_GroundTheory_Automorphic_Reduction_maxCompact_le_normOneGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.CuspidalSpectrum.finiteDimensional_span_cuspRep_maxCompact (φ : cuspForms K n) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k :
      (Reduction.maxCompact : Subgroup (AdelicGLn.AdelicGL K n)) =>
        cuspRep μ ⟨k, Reduction.maxCompact_le_normOneGL k.2⟩ (cuspToL2 μ φ))) := by sorry
