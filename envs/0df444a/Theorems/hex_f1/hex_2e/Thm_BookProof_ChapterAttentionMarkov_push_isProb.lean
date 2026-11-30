-- Prove2me | Theorems.hex_f1.hex_2e.Thm_BookProof_ChapterAttentionMarkov_push_isProb
-- name    : BookProof.ChapterAttentionMarkov.push_isProb
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T18:27:52.031976+00:00
-- url     : https://prove2.me/theorems/f12e8376-80ef-499a-abc5-a85777cab241
-- title:
--   `BookProof.ChapterAttentionMarkov.push_isProb` {P : Fin m → Fin m → ℝ} {p : Fin m → ℝ} (hP : IsStochastic P) (hp : IsProb p) : IsProb (push P p)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterAttentionMarkov`.
--
--   `BookProof.ChapterAttentionMarkov.push_isProb` {P : Fin m → Fin m → ℝ} {p : Fin m → ℝ} (hP : IsStochastic P) (hp : IsProb p) : IsProb (push P p)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterAttentionMarkov.push_isProb`.

-- Generated from ChapterAttentionMarkov.lean — theorem BookProof.ChapterAttentionMarkov.push_isProb
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Mathlib
import Definitions.hex_b5.hex_45.Def_ChapterAttentionMarkov
import Definitions.hex_40.hex_84.Def_ChapterDutchBook
open BookProof.ChapterDutchBook
open BookProof.ChapterAttentionMarkov


open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {m : ℕ}

theorem BookProof.ChapterAttentionMarkov.push_isProb {P : Fin m → Fin m → ℝ} {p : Fin m → ℝ} (hP : IsStochastic P)
    (hp : IsProb p) : IsProb (push P p) := by sorry
