-- Prove2me | Theorems.hex_e6.hex_9a.Thm_BookProof_ChapterH4_sirk_error_bound
-- name    : BookProof.ChapterH4.sirk_error_bound
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-09-12T07:40:11.636177+00:00
-- url     : https://prove2.me/theorems/e69adf0a-07d4-4260-87e5-e43b9d97370b
-- title:
--   (V : F →L[ℂ] E) (phiA psiX rX : E →L[ℂ] E) (psiB rB : F →L[ℂ] F) (C D : ℝ) (hphi : phiA = psiX) (hViso : ∀ x : F, ‖V x‖ = ‖x‖) (hVadj : ∀ v : E, ‖V.adjoint v‖ ≤ ‖v‖) (hrt : ∀ v : E, rX v = V (rB...
-- statement:
--   Lean 4 theorem `BookProof.ChapterH4.sirk_error_bound` (module `BookProof.ChapterH4`), source chapter `BookProof/ChapterChapterH4.lean`.
-- source:
--   https://github.com/leonardopedrio/timepiece/blob/61595bc/BookProof/ChapterChapterH4.lean

-- Generated from ChapterH4.lean — theorem BookProof.ChapterH4.sirk_error_bound
import Mathlib
import Definitions.hex_99.hex_7d.Def_ChapterH4
open BookProof.ChapterH4









open scoped BigOperators


noncomputable section





variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem BookProof.ChapterH4.sirk_error_bound
    (V : F →L[ℂ] E) (phiA psiX rX : E →L[ℂ] E) (psiB rB : F →L[ℂ] F)
    (C D : ℝ)
    (hphi : phiA = psiX)
    (hViso : ∀ x : F, ‖V x‖ = ‖x‖)
    (hVadj : ∀ v : E, ‖V.adjoint v‖ ≤ ‖v‖)
    (hrt : ∀ v : E, rX v = V (rB (V.adjoint v)))
    (hcx1 : ‖psiX - rX‖ ≤ C * D)
    (hcx2 : ‖psiB - rB‖ ≤ C * D)
    (v : E) :
    ‖phiA v - V (psiB (V.adjoint v))‖ ≤ 2 * C * D * ‖v‖ := by sorry
