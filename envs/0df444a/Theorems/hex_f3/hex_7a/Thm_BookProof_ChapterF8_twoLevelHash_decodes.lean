-- Prove2me | Theorems.hex_f3.hex_7a.Thm_BookProof_ChapterF8_twoLevelHash_decodes
-- name    : BookProof.ChapterF8.twoLevelHash_decodes
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-08T05:08:32.92212+00:00
-- url     : https://prove2.me/theorems/f37a8143-4759-407f-81cc-789d091b1dfc
-- title:
--   `BookProof.ChapterF8.twoLevelHash_decodes` {d k K : ℕ} (h : Fin d → Fin k) (g : Fin k → Fin K) (hg : Function.Injective g) (x : Fin d → ℝ) (j : Fin k) : twoLevelHash h g x (Finsupp
-- statement:
--   Prove the following Lean 4 theorem from `ChapterF8`.
--
--   `BookProof.ChapterF8.twoLevelHash_decodes` {d k K : ℕ} (h : Fin d → Fin k) (g : Fin k → Fin K) (hg : Function.Injective g) (x : Fin d → ℝ) (j : Fin k) : twoLevelHash h g x (Finsupp.single (g j) 1) = ((featureHash h x j : ℝ) : ℂ)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterF8.twoLevelHash_decodes`.

-- Generated from ChapterF8.lean — theorem BookProof.ChapterF8.twoLevelHash_decodes
import Mathlib
import Definitions.hex_8c.hex_54.Def_ChapterF8
import Definitions.hex_65.hex_6c.Def_ChapterNavierStokesFockManyMode
open BookProof.NavierStokesFlow.FockManyMode
open BookProof.ChapterF8


noncomputable section

open scoped BigOperators

theorem BookProof.ChapterF8.twoLevelHash_decodes {d k K : ℕ} (h : Fin d → Fin k) (g : Fin k → Fin K)
    (hg : Function.Injective g) (x : Fin d → ℝ) (j : Fin k) :
    twoLevelHash h g x (Finsupp.single (g j) 1) = ((featureHash h x j : ℝ) : ℂ) := by sorry
