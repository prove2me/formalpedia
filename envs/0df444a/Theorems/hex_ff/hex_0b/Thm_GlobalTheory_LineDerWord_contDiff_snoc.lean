-- Prove2me | Theorems.hex_ff.hex_0b.Thm_GlobalTheory_LineDerWord_contDiff_snoc
-- name    : GlobalTheory.LineDerWord.contDiff_snoc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:43:34.36124+00:00
-- url     : https://prove2.me/theorems/ff0b3855-3cfe-5ac5-8744-86d2f3bee7c4
-- title:
--   Line Der Word: cont Diff snoc
-- statement:
--   The Line Der Word construction uses the cont Diff snoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean#L130-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean#L130-L135

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_44.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeCommTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.LineDerWord

theorem GlobalTheory.LineDerWord.contDiff_snoc (k : ℕ) :
    ContDiff ℝ ∞ (fun p : (Fin k → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin (k+1) → ℝ)) := by sorry
