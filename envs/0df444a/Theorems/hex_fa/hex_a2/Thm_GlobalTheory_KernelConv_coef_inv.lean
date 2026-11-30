-- Prove2me | Theorems.hex_fa.hex_a2.Thm_GlobalTheory_KernelConv_coef_inv
-- name    : GlobalTheory.KernelConv.coef_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:18:18.154123+00:00
-- url     : https://prove2.me/theorems/faa2ce07-307a-577d-939a-14837a59a0ae
-- title:
--   Kernel Conv: coef inv
-- statement:
--   The Kernel Conv construction uses the coef inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutomorphicKernelConvergenceProperties.lean#L14-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutomorphicKernelConvergenceProperties.lean#L14-L34

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_ee.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesKernelSummableWithBoundStatement
import Definitions.hex_8a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousAutomorphicKernelDiscreteSeriesTestStatement
import Definitions.hex_21.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicKernelConvergenceProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.KernelConv

theorem GlobalTheory.KernelConv.coef_inv {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) (w : H) (g : UJ ε) :
    ⟪w, σ (uMat g⁻¹) w⟫_ℂ = star ⟪w, σ (uMat g) w⟫_ℂ := by sorry
