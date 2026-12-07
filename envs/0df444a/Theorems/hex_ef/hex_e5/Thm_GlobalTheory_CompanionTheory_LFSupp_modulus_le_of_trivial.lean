-- Prove2me | Theorems.hex_ef.hex_e5.Thm_GlobalTheory_CompanionTheory_LFSupp_modulus_le_of_trivial
-- name    : GlobalTheory.CompanionTheory.LFSupp.modulus_le_of_trivial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:20.097586+00:00
-- url     : https://prove2.me/theorems/efe527d6-d973-59bd-b858-45c3c9f7477b
-- title:
--   LFSupp: modulus le of trivial
-- statement:
--   The LFSupp construction uses the modulus le of trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionSupport.lean#L75-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionSupport.lean#L75-L87

import Mathlib
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_6f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFSupp
open ValuativeRel NNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFSupp.modulus_le_of_trivial {ψ : AddChar F Circle} {y : F} (hy : y ∈ valBall F (-1))
    (hy1 : ψ y ≠ 1) {n : ℤ} (c : Fˣ) (h : ∀ x ∈ valBall F n, ψ ((c : F) * x) = 1) :
    GroundTheory.LocalField.modulus (c : F) ≤ (residueCard F : ℝ≥0) ^ (n + 1) := by sorry
