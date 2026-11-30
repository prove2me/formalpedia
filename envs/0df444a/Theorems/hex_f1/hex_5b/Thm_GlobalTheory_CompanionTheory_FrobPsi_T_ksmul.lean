-- Prove2me | Theorems.hex_f1.hex_5b.Thm_GlobalTheory_CompanionTheory_FrobPsi_T_ksmul
-- name    : GlobalTheory.CompanionTheory.FrobPsi.T_ksmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:39:49.243582+00:00
-- url     : https://prove2.me/theorems/f15b9a07-4b52-4f5e-9f3f-067e390ead6f
-- title:
--   Frob Psi: T ksmul
-- statement:
--   The Frob Psi construction uses the T ksmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TracePairingSmulDual.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TracePairingSmulDual.lean#L8-L15

import Mathlib
import Definitions.hex_8b.hex_43.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_PsiApply
import Definitions.hex_dd.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TracePairingSmulDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.Pb.Psi
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrobPsi

theorem GlobalTheory.CompanionTheory.FrobPsi.T_ksmul : ∀ {W A C₀ : Type} [CommRing W] [CommRing A] [CommRing C₀] [Algebra W A] {K₀ : Type} [Field K₀] [Algebra W K₀] {L : Type 1} [AddCommGroup L] [Module W L] (c : A →+* C₀) (k : K₀ →+* C₀) (hk : ∀ w : W, k (algebraMap W K₀ w) = c (algebraMap W A w)), ∀ (x : K₀) (f : Module.Dual K₀ (K₀ ⊗[W] L)) (z : A ⊗[W] L), T c k hk (x • f) z = k x * T c k hk f z := by sorry
