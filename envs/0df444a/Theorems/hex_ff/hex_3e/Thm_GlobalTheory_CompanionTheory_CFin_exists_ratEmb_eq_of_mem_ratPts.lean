-- Prove2me | Theorems.hex_ff.hex_3e.Thm_GlobalTheory_CompanionTheory_CFin_exists_ratEmb_eq_of_mem_ratPts
-- name    : GlobalTheory.CompanionTheory.CFin.exists_ratEmb_eq_of_mem_ratPts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:22:01.708171+00:00
-- url     : https://prove2.me/theorems/ff3e9429-6789-53cf-a19a-33fc4a76000b
-- title:
--   CFin: exists rat Emb eq of mem rat Pts
-- statement:
--   The CFin construction uses the exists rat Emb eq of mem rat Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalPointsEqEmbedding.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalPointsEqEmbedding.lean#L11-L15

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_2b.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalPointsEqEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CFin

theorem GlobalTheory.CompanionTheory.CFin.exists_ratEmb_eq_of_mem_ratPts : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (g : GAd σ J), g ∈ ratPts σ J → ∃ η : GRat σ J, g = ratEmb σ J η := by sorry
