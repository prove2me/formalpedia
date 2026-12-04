-- Prove2me | Theorems.hex_fc.hex_47.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_altPoint_le
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.norm_altPoint_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:53:54.421774+00:00
-- url     : https://prove2.me/theorems/fc47c27f-c803-59bf-8ef3-6a330ab95684
-- title:
--   Cuspidal Spectrum: norm alt Point le
-- statement:
--   The Cuspidal Spectrum construction uses the norm alt Point le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/DiffBound.lean#L56-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/DiffBound.lean#L56-L65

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.norm_altPoint_le {k : ℕ} {Y : Fin k → ArchMatrix K n} {R : ℝ} (hR : ∀ i, ‖Y i‖ ≤ R)
    (ε : Fin k → Bool) : ‖altPoint Y ε‖ ≤ k * R := by sorry
