-- Prove2me | Theorems.hex_ea.hex_9d.Thm_GlobalTheory_CompanionTheory_RankinTestVector_test_vector_hecke_sum
-- name    : GlobalTheory.CompanionTheory.RankinTestVector.test_vector_hecke_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:28.4846+00:00
-- url     : https://prove2.me/theorems/ea9de8d5-e36d-5265-8ed4-9e30a249c0a3
-- title:
--   Rankin Test Vector: test vector hecke sum
-- statement:
--   The Rankin Test Vector construction uses the test vector hecke sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L354-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L354-L384

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_0c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTestVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RankinTestVector.test_vector_hecke_sum {n : ℕ} (hn : 1 ≤ n) {μ : Fˣ →* ℂˣ} (hk : unitFiltrationUnits F n ≤ μ.ker)
    {v : Fˣ} (hv : v ∈ unitFiltrationUnits F (n - 1)) (hv1 : μ v ≠ 1) {ϖ : Fˣ} {B : Finset F}
    (hB : Ad3.R.Reps ϖ B) (r : Fin 2 → F) :
    ∑ b ∈ B, phi0 n μ (r ᵥ* ((Ad3.R.upm ϖ b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) =
      (B.card : ℂ) * phi0 n μ r := by sorry
