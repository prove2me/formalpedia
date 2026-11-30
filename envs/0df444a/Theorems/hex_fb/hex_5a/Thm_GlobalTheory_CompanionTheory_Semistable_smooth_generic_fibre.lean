-- Prove2me | Theorems.hex_fb.hex_5a.Thm_GlobalTheory_CompanionTheory_Semistable_smooth_generic_fibre
-- name    : GlobalTheory.CompanionTheory.Semistable.smooth_generic_fibre
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:08:28.566596+00:00
-- url     : https://prove2.me/theorems/fb5ad50b-fada-4ffd-bfe2-0a7396e2b87e
-- title:
--   Semistable: smooth generic fibre
-- statement:
--   The Semistable construction uses the smooth generic fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemistableGenericFibreLocalization.lean#L158-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemistableGenericFibreLocalization.lean#L158-L161

import Mathlib
import Definitions.hex_41.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableGenericFibreLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Semistable
open MvPolynomial

theorem GlobalTheory.CompanionTheory.Semistable.smooth_generic_fibre : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ → ∀ (m r : ℕ), 1 ≤ r → r ≤ m → ∀ (F : Type) [Field F] [Algebra O F] [IsLocalization.Away ϖ F], (IsLocalization.Away.map F (Localization.Away (algebraMap O (MvPolynomial (Fin m) O ⧸ Ideal.span {(∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < r), MvPolynomial.X i) - MvPolynomial.C ϖ}) ϖ)) (algebraMap O (MvPolynomial (Fin m) O ⧸ Ideal.span {(∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < r), MvPolynomial.X i) - MvPolynomial.C ϖ})) ϖ).Smooth := by sorry
