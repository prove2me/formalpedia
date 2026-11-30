-- Prove2me | Theorems.hex_de.hex_05.Thm_GroundTheory_Automorphic_GJMatrix_continuous_finiteAdelicChar_sum_mul
-- name    : GroundTheory.Automorphic.GJMatrix.continuous_finiteAdelicChar_sum_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:43:57.854957+00:00
-- url     : https://prove2.me/theorems/de0521ac-cc6a-5fe0-998a-e06f3c8f9451
-- title:
--   GJMatrix: continuous finite Adelic Char sum mul
-- statement:
--   The GJMatrix construction uses the continuous finite Adelic Char sum mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L221-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L221-L224

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing nonZeroDivisors Pointwise
noncomputable section
variable (K : Type*) [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable {K}

theorem GroundTheory.Automorphic.GJMatrix.continuous_finiteAdelicChar_sum_mul (y : ι → 𝔸ᶠ[K]) :
    Continuous fun x : ι → 𝔸ᶠ[K] ↦ (finiteAdelicChar K (∑ i, x i * y i) : ℂ) := by sorry
