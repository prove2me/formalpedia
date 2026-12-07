-- Prove2me | Theorems.hex_e2.hex_3b.Thm_GlobalTheory_T_rational_unitary_sends_isotropic
-- name    : GlobalTheory.T.rational_unitary_sends_isotropic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:40:20.260525+00:00
-- url     : https://prove2.me/theorems/e23bbf7f-4bd4-57ed-bcc0-0933b2630cfa
-- title:
--   T: rational unitary sends isotropic
-- statement:
--   The T construction uses the rational unitary sends isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalUnitarySendsIsotropicStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalUnitarySendsIsotropicStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalUnitarySendsIsotropic
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_08.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalUnitarySendsIsotropicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rational_unitary_sends_isotropic : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E), IsWittFrame σ J X Y → ∀ v : Fin n → E, v ≠ 0 → hE σ J v v = 0 → ∃ γ ∈ ratPts σ J, Sends σ J γ (Xᵀ 0) v := by sorry
