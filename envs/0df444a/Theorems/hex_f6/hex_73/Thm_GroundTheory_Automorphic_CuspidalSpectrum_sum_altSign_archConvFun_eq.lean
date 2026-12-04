-- Prove2me | Theorems.hex_f6.hex_73.Thm_GroundTheory_Automorphic_CuspidalSpectrum_sum_altSign_archConvFun_eq
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.sum_altSign_archConvFun_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:54:11.853611+00:00
-- url     : https://prove2.me/theorems/f673fc36-0eaa-598a-83fd-687d01001bdc
-- title:
--   Cuspidal Spectrum: sum alt Sign arch Conv Fun eq
-- statement:
--   The Cuspidal Spectrum construction uses the sum alt Sign arch Conv Fun eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/DiffBound.lean#L101-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/DiffBound.lean#L101-L131

import Mathlib
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_0d.hex_ee.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_MixedDifference
import Definitions.hex_0b.hex_8d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DiffBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure] {β : ArchMatrix K n → ℝ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.sum_altSign_archConvFun_eq (hβ : Continuous β) (hβc : HasCompactSupport β)
    (hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n))
    (h : CompactlySupportedContinuousMap (normOneGL K n) ℂ) {k : ℕ} {Y : Fin k → ArchMatrix K n}
    (hY : ∀ i j, Y i * Y j = 0) {C : (Fin k → Bool) → ArchUnits K n}
    (hC : ∀ ε, ((C ε : ArchUnits K n) : ArchMatrix K n) = 1 + altPoint Y ε) (w : normOneGL K n) :
    ∑ ε, (altSign ε : ℂ) * archConvFun ν β h ((archProj K n (C ε))⁻¹ * w) =
      ∫ A : ArchUnits K n, ((altSum k β (fun i => -(Y i * (A : ArchMatrix K n)))
        (A : ArchMatrix K n) : ℝ) : ℂ) * h ((archProj K n A)⁻¹ * w) ∂ν := by sorry
