-- Prove2me | Theorems.hex_f3.hex_b2.Thm_GlobalTheory_T_levi_normalizes_unipotent_ter
-- name    : GlobalTheory.T.levi_normalizes_unipotent_ter
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:35:17.843214+00:00
-- url     : https://prove2.me/theorems/f3b2a292-3621-5a3c-a633-dc7e49079eb3
-- title:
--   T: levi normalizes unipotent ter
-- statement:
--   The T construction uses the levi normalizes unipotent ter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviNormalizesUnipotentTerStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviNormalizesUnipotentTerStatement.lean#L8-L9

import Mathlib
import Definitions.hex_7b.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviNormalizesUnipotentTer
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_1d.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviNormalizesUnipotentTerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.levi_normalizes_unipotent_ter : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y → ∀ m ∈ leviMin σ J X Y, ∀ u ∈ unipMin σ J X, m⁻¹ * u * m ∈ unipMin σ J X := by sorry
