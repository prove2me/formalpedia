-- Prove2me | Theorems.hex_fb.hex_6f.Thm_GlobalTheory_WachRank_mat_identity
-- name    : GlobalTheory.WachRank.mat_identity
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:36:07.649718+00:00
-- url     : https://prove2.me/theorems/fb6f01dc-aaa8-5fd1-9daf-29aad5a58e11
-- title:
--   Wach Rank: mat identity
-- statement:
--   The Wach Rank construction uses the mat identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankReducedLetterMatrixEqRankModMaximal.lean#L25-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankReducedLetterMatrixEqRankModMaximal.lean#L25-L37

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_4a.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeckeLFunctionIdealEulerProduct
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankReducedLetterMatrixEqRankModMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachRank

theorem GlobalTheory.WachRank.mat_identity {S M M' : Type} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
    {n n' : ℕ} (u : Fin n → M) (B' : Module.Basis (Fin n') S M') (v : Fin n → M) (v' : Fin n' → M')
    (G : Mx S n n) (G' : Mx S n' n') (X Y : Mx S n' n) (f : M →ₗ[S] M')
    (hv : ∀ k, v k = ∑ j, G j k • u j) (hv' : ∀ k, v' k = ∑ j, G' j k • B' j)
    (hX : ∀ k, f (v k) = ∑ m, X m k • v' m) (hY : ∀ k, f (u k) = ∑ m, Y m k • B' m) : G' * X = Y * G := by sorry
