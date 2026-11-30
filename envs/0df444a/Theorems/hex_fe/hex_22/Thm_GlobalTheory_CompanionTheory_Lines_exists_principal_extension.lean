-- Prove2me | Theorems.hex_fe.hex_22.Thm_GlobalTheory_CompanionTheory_Lines_exists_principal_extension
-- name    : GlobalTheory.CompanionTheory.Lines.exists_principal_extension
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:04:12.681943+00:00
-- url     : https://prove2.me/theorems/fe22c1c7-cb5a-4150-a031-6b2e168a4bfc
-- title:
--   Lines: exists principal extension
-- statement:
--   The Lines construction uses the exists principal extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/IdealNormPrincipalInExtension.lean#L72-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/IdealNormPrincipalInExtension.lean#L72-L89

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_11.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDenominatorPrimesPrescribed
import Definitions.hex_b4.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GroundTheory.Heights₂.Heights
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Lines

theorem GlobalTheory.CompanionTheory.Lines.exists_principal_extension : ∀ (K : Type) [Field K] [NumberField K] (I : Ideal (𝓞 K)),
    I ≠ ⊥ → ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K') (y : 𝓞 K'),
      y ≠ 0 ∧ y ∈ I.map (algebraMap (𝓞 K) (𝓞 K')) ∧
        |((Algebra.norm ℚ (y : K') : ℚ) : ℝ)| = (I.absNorm : ℝ) ^ Module.finrank K K' := by sorry
