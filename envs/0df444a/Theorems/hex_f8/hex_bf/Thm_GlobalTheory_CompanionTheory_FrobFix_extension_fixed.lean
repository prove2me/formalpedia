-- Prove2me | Theorems.hex_f8.hex_bf.Thm_GlobalTheory_CompanionTheory_FrobFix_extension_fixed
-- name    : GlobalTheory.CompanionTheory.FrobFix.extension_fixed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:52:44.57621+00:00
-- url     : https://prove2.me/theorems/f8bff57e-7564-43fa-a550-bcf265075172
-- title:
--   Frob Fix: extension fixed
-- statement:
--   The Frob Fix construction uses the extension fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorEvalFixedOfFixed.lean#L8-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorEvalFixedOfFixed.lean#L8-L34

import Mathlib
import Definitions.hex_8b.hex_43.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_PsiApply
import Definitions.hex_06.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEvalFixedOfFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.Pb.Psi
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrobFix

theorem GlobalTheory.CompanionTheory.FrobFix.extension_fixed : ∀ {W C₀ : Type} [CommRing W] [CommRing C₀] {K₀ : Type} [Field K₀] [Algebra W K₀] {L : Type 1} [AddCommGroup L] [Module W L] (k : K₀ →+* C₀) {B : Type} [Field B] [IsFractionRing W K₀] (ι : C₀ →+* B) (σB : B →+* B) (h : L →+ B) (E : K₀ ⊗[W] L →+ B), (∀ x y, E (x ⊗ₜ y) = ι (k x) * h y) → (∀ w, σB (ι (k (algebraMap W K₀ w))) = ι (k (algebraMap W K₀ w))) → (∀ y, σB (h y) = h y) → ∀ v : K₀ ⊗[W] L, σB (E v) = E v := by sorry
