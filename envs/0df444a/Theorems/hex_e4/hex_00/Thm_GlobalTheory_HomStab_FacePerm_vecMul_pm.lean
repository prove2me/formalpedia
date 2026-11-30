-- Prove2me | Theorems.hex_e4.hex_00.Thm_GlobalTheory_HomStab_FacePerm_vecMul_pm
-- name    : GlobalTheory.HomStab.FacePerm.vecMul_pm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:43:46.925643+00:00
-- url     : https://prove2.me/theorems/e400323d-0e57-5b57-8bb9-3b1c4c96276b
-- title:
--   Face Perm: vec Mul pm
-- statement:
--   The Face Perm construction uses the vec Mul pm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/FaceStdSeqGLConjugateCommutingStab.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/FaceStdSeqGLConjugateCommutingStab.lean#L40-L45

import Mathlib
import Definitions.hex_7b.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_MemSplitSeqIff
import Definitions.hex_75.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KAcyclicHomology
import Definitions.hex_a2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_FaceStdSeqGLConjugateCommutingStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab GlobalTheory.SeqCx UpperTheory.V.KL
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HomStab GlobalTheory.HomStab.FacePerm
variable (R : Type) [CommRing R] {n : ℕ}

theorem GlobalTheory.HomStab.FacePerm.vecMul_pm (f g : Fin n → Fin n) (h1 : ∀ k, f (g k) = k) (h2 : ∀ k, g (f k) = k) (k : Fin n) :
    (fun a : Fin n => if a = k then (1 : R) else 0) ᵥ* pm R g = fun c => if c = f k then 1 else 0 := by sorry
