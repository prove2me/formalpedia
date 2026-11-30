-- Prove2me | Theorems.hex_f5.hex_4a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Gens_exists_totPos_basis_0f472b3ac019
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Gens_exists_totPos_basis_0f472b3ac019
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:09:34.599973+00:00
-- url     : https://prove2.me/theorems/f54aa61b-3643-5831-8d8f-fcd17877cf70
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Gens exists tot Pos basis 0f472b3ac019: P2 M Global Theory Companion Theory Hypotheses  Shintani Gens exists tot Pos basis 0f472b3ac019
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Gens exists tot Pos basis 0f472b3ac019 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Gens exists tot Pos basis 0f472b3ac019 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsTotallyPositiveBasisPositiveCoords.lean#L19-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsTotallyPositiveBasisPositiveCoords.lean#L19-L68

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_76.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TotallyRealFieldDenseEmbeddingsStatement
import Definitions.hex_78.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CardRealEmbeddingsEqFinrankStatement
import Definitions.hex_c0.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NearIdentityMatrixPositiveSolutionStatement
import Definitions.hex_93.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsTotallyPositiveBasisPositiveCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Gens

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Gens_exists_totPos_basis_0f472b3ac019 : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (M : ℝ),
    ∃ (κ : Type) (_ : Fintype κ) (b : Module.Basis κ ℚ F), (∀ i, TotPos F (b i)) ∧
      ∀ x : F, TotPos F x → (∀ σ τ : F →+* ℝ, σ x ≤ M * τ x) → ∀ i, 0 < b.repr x i := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Gens».«exists_totPos_basis» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Gens_exists_totPos_basis_0f472b3ac019
