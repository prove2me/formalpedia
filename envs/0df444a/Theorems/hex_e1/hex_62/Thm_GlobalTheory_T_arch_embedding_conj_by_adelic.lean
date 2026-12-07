-- Prove2me | Theorems.hex_e1.hex_62.Thm_GlobalTheory_T_arch_embedding_conj_by_adelic
-- name    : GlobalTheory.T.arch_embedding_conj_by_adelic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:48:43.100012+00:00
-- url     : https://prove2.me/theorems/e16256e9-c9f9-5a3d-b04b-b590c741d5a3
-- title:
--   T: arch embedding conj by adelic
-- statement:
--   The T construction uses the arch embedding conj by adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchEmbeddingConjByAdelicStatement.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchEmbeddingConjByAdelicStatement.lean#L8-L11

import Mathlib
import Definitions.hex_78.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchEmbeddingConjByAdelic
import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchEmbeddingConjByAdelicStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.arch_embedding_conj_by_adelic : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (w : InfinitePlace F) (y : GArch σ J w) (b : GAd σ J),
      b⁻¹ * embArch σ J w y * b = embArch σ J w ((projArch σ J w b)⁻¹ * y * projArch σ J w b) := by sorry
