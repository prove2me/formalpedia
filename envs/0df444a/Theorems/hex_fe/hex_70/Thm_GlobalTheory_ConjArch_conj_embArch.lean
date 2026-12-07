-- Prove2me | Theorems.hex_fe.hex_70.Thm_GlobalTheory_ConjArch_conj_embArch
-- name    : GlobalTheory.ConjArch.conj_embArch
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:04:51.061317+00:00
-- url     : https://prove2.me/theorems/fe70763e-f1da-5d59-bcd0-848d962ca391
-- title:
--   Conj Arch: conj emb Arch
-- statement:
--   The Conj Arch construction uses the conj emb Arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchEmbeddingConjByAdelic.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchEmbeddingConjByAdelic.lean#L8-L17

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_78.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchEmbeddingConjByAdelic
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
open GlobalTheory GlobalTheory.ConjArch

theorem GlobalTheory.ConjArch.conj_embArch (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (w : InfinitePlace F) (y : GArch σ J w) (b : GAd σ J) :
    b⁻¹ * embArch σ J w y * b = embArch σ J w ((projArch σ J w b)⁻¹ * y * projArch σ J w b) := by sorry
