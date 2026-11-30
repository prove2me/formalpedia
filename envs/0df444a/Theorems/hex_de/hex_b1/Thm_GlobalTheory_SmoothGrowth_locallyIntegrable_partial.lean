-- Prove2me | Theorems.hex_de.hex_b1.Thm_GlobalTheory_SmoothGrowth_locallyIntegrable_partial
-- name    : GlobalTheory.SmoothGrowth.locallyIntegrable_partial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:04:39.655131+00:00
-- url     : https://prove2.me/theorems/deb19ab9-80db-5890-a7e0-5f272036005c
-- title:
--   Smooth Growth: locally Integrable partial
-- statement:
--   The Smooth Growth construction uses the locally Integrable partial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConvolutionSmoothL2.lean#L85-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConvolutionSmoothL2.lean#L85-L100

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_49.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuous
import Definitions.hex_c0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightConvolutionOperatorAeEqIntegralAdelicStatement
import Definitions.hex_90.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeLipschitzPropertiesStatement
import Definitions.hex_0d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitaryStatement
import Definitions.hex_20.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalL2BoundHeightStatement
import Definitions.hex_14.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConvolutionSmoothL2
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
noncomputable section
open GlobalTheory GlobalTheory.SmoothGrowth

theorem GlobalTheory.SmoothGrowth.locallyIntegrable_partial {X Z : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] (μ : Measure X) (ν : Measure Z) [SFinite μ] [SFinite ν]
    (K : Set Z) (hK : MeasurableSet K) (e : Z → ℂ) (he : AEStronglyMeasurable e ν) (M : ℝ) (hM : ∀ k, ‖e k‖ ≤ M)
    (hs : ∀ k, k ∉ K → e k = 0) (h : X × Z → ℂ)
    (hi : ∀ V, IsCompact V → IntegrableOn h (V ×ˢ K) (μ.prod ν)) :
    LocallyIntegrable (fun z => ∫ k, e k * h (z, k) ∂ν) μ := by sorry
