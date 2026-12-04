-- Prove2me | Theorems.hex_f7.hex_97.Thm_GroundTheory_Automorphic_CuspidalSpectrum_uAction_uJ_succ
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.uAction_uJ_succ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:03:07.57515+00:00
-- url     : https://prove2.me/theorems/f79700ae-f18f-52d1-af03-58ce6cb20358
-- title:
--   Cuspidal Spectrum: u Action u J succ
-- statement:
--   The Cuspidal Spectrum construction uses the u Action u J succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L158-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L158-L162

import Mathlib
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.uAction_uJ_succ {k : ℕ} (J : Fin (k + 1) → Fin (archDim K n)) (ψ : archSmooth K n) :
    uAction (uJ (k + 1) J) ψ =
      uAction (uJ k (Fin.tail J)) (uAction (UniversalEnvelopingAlgebra.ι ℝ
        (lieOf (archBasis K n (J 0)))) ψ) := by sorry
