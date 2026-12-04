-- Prove2me | Theorems.hex_dc.hex_d5.Thm_GlobalTheory_BesselMapOne_exists_ext_at
-- name    : GlobalTheory.BesselMapOne.exists_ext_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:11:03.303555+00:00
-- url     : https://prove2.me/theorems/dcd5b92f-47f9-5ea5-a28e-f537bd82cff8
-- title:
--   Bessel Map One: exists ext at
-- statement:
--   The Bessel Map One construction uses the exists ext at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFrameTranslatedPerpOfIsFrame.lean#L111-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFrameTranslatedPerpOfIsFrame.lean#L111-L157

import Mathlib
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BesselFormsTrivialNeBot
import Definitions.hex_a5.hex_a9.Def_Formalism_PeriodIntegrals_BesselMapUniq
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupSecondKindCoordinatesNearOne
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_a6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContDiffOnIffLocalExtension
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter
open scoped ContDiff
open GlobalTheory GlobalTheory.BesselMapOne
open Formalism.MainNotions.S Formalism.L2.Theta Formalism.QuantumDeterminants GlobalTheory.SmVec
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {J : Matrix (Fin n) (Fin n) ℂ}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.BesselMapOne.exists_ext_at (hH : Jᴴ = J) (h2 : J * J = 1) (hσ : IsURepOn (UH J) σ) {v : H} (hv : v ∈ smSub J σ)
    {u : Matrix (Fin n) (Fin n) ℂ} (hu : u ∈ UH J) :
    ∃ F : (Fin n → Fin n → ℂ) → H, ContDiffAt ℝ ∞ F (Matrix.of.symm u) ∧
      ∀ᶠ g in 𝓝 u, g ∈ UH J → σ g v = F (Matrix.of.symm g) := by sorry
