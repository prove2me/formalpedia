-- Prove2me | Theorems.hex_ff.hex_7b.Thm_GlobalTheory_TieStd_exists_coeff_of_mem_colSpan
-- name    : GlobalTheory.TieStd.exists_coeff_of_mem_colSpan
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:14:20.470455+00:00
-- url     : https://prove2.me/theorems/ff7b1de1-ad53-5f50-b7d3-530be3192fe0
-- title:
--   Tie Std: exists coeff of mem col Span
-- statement:
--   The Tie Std construction uses the exists coeff of mem col Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianWittFrameUnipotentLeFlagUnipotent.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianWittFrameUnipotentLeFlagUnipotent.lean#L10-L21

import Mathlib
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_8b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTSubmatrixMul
import Definitions.hex_f7.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffOfMemColSpan
import Definitions.hex_8c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianWittFrameUnipotentLeFlagUnipotent
import Theorems.hex_8f.hex_18.Thm_GlobalTheory_ColumnSpanCoefficients_exists_coeff_of_mem_colSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open scoped TensorProduct
open GlobalTheory GlobalTheory.TieStd

theorem GlobalTheory.TieStd.exists_coeff_of_mem_colSpan {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {n r s : ℕ} (hs : s ≤ r) (X : Matrix (Fin n) (Fin r) E) (I : Set (Fin r)) (P : Fin s → Prop)
    (hI : ∀ i ∈ I, ∃ j, Fin.castLE hs j = i ∧ P j) {y : Fin n → AF F ⊗[F] E}
    (hy : y ∈ GlobalTheory.StdPar.colSpan F X I) :
    ∃ a : Fin s → AF F ⊗[F] E, (∀ j, ¬ P j → a j = 0) ∧ adMat F (X.submatrix id (Fin.castLE hs)) *ᵥ a = y := by sorry
