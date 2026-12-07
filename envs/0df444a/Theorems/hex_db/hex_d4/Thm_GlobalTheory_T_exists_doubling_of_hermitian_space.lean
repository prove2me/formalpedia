-- Prove2me | Theorems.hex_db.hex_d4.Thm_GlobalTheory_T_exists_doubling_of_hermitian_space
-- name    : GlobalTheory.T.exists_doubling_of_hermitian_space
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:17:34.745821+00:00
-- url     : https://prove2.me/theorems/dbd4f144-a8ff-5842-84f0-9835de11b1cf
-- title:
--   T: exists doubling of hermitian space
-- statement:
--   The T construction uses the exists doubling of hermitian space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDoublingOfHermitianSpaceStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDoublingOfHermitianSpaceStatement.lean#L10-L12

import Mathlib
import Definitions.hex_a0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDoublingOfHermitianSpace
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_bb.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDoublingOfHermitianSpaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_doubling_of_hermitian_space : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ (n r s' : ℕ) (X : Spc F E n), X.IsHerm σ B r s' →
    ∃ (X₂ : Spc F E (n + n)) (i : UA σ X.J × UA σ X.J →* UA σ X₂.J) (K₂ : Subgroup (UA σ X₂.J)), IsDbl B X X₂ i K₂ := by sorry
