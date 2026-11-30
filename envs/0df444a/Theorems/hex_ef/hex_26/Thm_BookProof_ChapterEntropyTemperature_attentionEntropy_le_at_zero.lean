-- Prove2me | Theorems.hex_ef.hex_26.Thm_BookProof_ChapterEntropyTemperature_attentionEntropy_le_at_zero
-- name    : BookProof.ChapterEntropyTemperature.attentionEntropy_le_at_zero
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-08T02:49:46.021367+00:00
-- url     : https://prove2.me/theorems/ef262e5a-b985-4ee9-9629-93efe77b16a1
-- title:
--   `BookProof.ChapterEntropyTemperature.attentionEntropy_le_at_zero` (s : Fin m → ℝ) (i : Fin m) {beta : ℝ} (hbeta : 0 ≤ beta) : attentionEntropy beta s ≤ attentionEntropy 0 s
-- statement:
--   Prove the following Lean 4 theorem from `ChapterEntropyTemperature`.
--
--   `BookProof.ChapterEntropyTemperature.attentionEntropy_le_at_zero` (s : Fin m → ℝ) (i : Fin m) {beta : ℝ} (hbeta : 0 ≤ beta) : attentionEntropy beta s ≤ attentionEntropy 0 s
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterEntropyTemperature.attentionEntropy_le_at_zero`.

-- Generated from ChapterEntropyTemperature.lean — theorem BookProof.ChapterEntropyTemperature.attentionEntropy_le_at_zero
import Definitions.hex_be.hex_ce.Def_ChapterAttentionEntropy
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Mathlib
import Definitions.hex_97.hex_db.Def_ChapterEntropyTemperature
open BookProof.ChapterEntropyTemperature


open scoped BigOperators

noncomputable section


open BookProof.ChapterAttentionEntropy BookProof.ChapterSoftmaxSharpness

variable {m : ℕ}

theorem BookProof.ChapterEntropyTemperature.attentionEntropy_le_at_zero (s : Fin m → ℝ) (i : Fin m) {beta : ℝ}
    (hbeta : 0 ≤ beta) : attentionEntropy beta s ≤ attentionEntropy 0 s := by sorry
