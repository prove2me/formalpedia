-- Prove2me | Theorems.hex_fe.hex_b5.Thm_GroundTheory_Automorphic_CuspidalSpectrum_diffSum_eq_altSum
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.diffSum_eq_altSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:22:25.630582+00:00
-- url     : https://prove2.me/theorems/feb5117a-a7e7-58b2-aa10-030e9bdb2326
-- title:
--   Cuspidal Spectrum: diff Sum eq alt Sum
-- statement:
--   The Cuspidal Spectrum construction uses the diff Sum eq alt Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L87-L92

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.diffSum_eq_altSum (ψ : AdelicGLn.AdelicGL K n → ℂ) (x : AdelicGLn.AdelicGL K n) {k : ℕ}
    (Y : Fin k → ArchMatrix K n) :
    diffSum ψ x Y = altSum k (fun Z => ψ (x * archExp Z)) Y 0 := by sorry
