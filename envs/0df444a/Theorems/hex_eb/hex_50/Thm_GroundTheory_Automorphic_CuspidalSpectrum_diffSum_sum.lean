-- Prove2me | Theorems.hex_eb.hex_50.Thm_GroundTheory_Automorphic_CuspidalSpectrum_diffSum_sum
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.diffSum_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:44:13.50624+00:00
-- url     : https://prove2.me/theorems/eb502f78-a5d7-5e3d-a918-ad4df7ae8a85
-- title:
--   Cuspidal Spectrum: diff Sum sum
-- statement:
--   The Cuspidal Spectrum construction uses the diff Sum sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L111-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L111-L117

import Mathlib
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.diffSum_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ψ : ι → AdelicGLn.AdelicGL K n → ℂ)
    (x : AdelicGLn.AdelicGL K n) {k : ℕ} (Y : Fin k → ArchMatrix K n) :
    diffSum (fun g => ∑ j ∈ s, c j * ψ j g) x Y = ∑ j ∈ s, c j * diffSum (ψ j) x Y := by sorry
