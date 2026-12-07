-- Prove2me | Theorems.hex_e9.hex_aa.Thm_GlobalTheory_OffVLocalWeights_lintegral_weight_eq_of_approx
-- name    : GlobalTheory.OffVLocalWeights.lintegral_weight_eq_of_approx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:03:47.586578+00:00
-- url     : https://prove2.me/theorems/e9aadfbd-2a6c-5529-b50b-563a12be0e1f
-- title:
--   Off VLocal Weights: lintegral weight eq of approx
-- statement:
--   The Off VLocal Weights construction uses the lintegral weight eq of approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalizingWeightEqualOffPlaceMasses.lean#L123-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalizingWeightEqualOffPlaceMasses.lean#L123-L149

import Mathlib
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftPRouteSmall
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Definitions.hex_56.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodingerStatement
import Definitions.hex_ae.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpace
import Definitions.hex_9b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroMemSchA
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_8e.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTrigPolynomialIndicatorAwayFromPlaceStatement
import Definitions.hex_97.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSmoothBumpWithTrigonometricExpansionStatement
import Definitions.hex_38.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizingWeightEqualOffPlaceMasses
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open ValuativeRel
open scoped GlobalTheory.VacAny
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.OffVLocalWeights

theorem GlobalTheory.OffVLocalWeights.lintegral_weight_eq_of_approx : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (f g h : X → ENNReal) (m : ℕ → X → ℂ) (C : ℝ),
    Measurable f → Measurable g → (∀ n, Measurable (m n)) → ∫⁻ x, f x ∂μ < ⊤ → ∫⁻ x, g x ∂μ < ⊤ →
    (∀ n, ∫⁻ x, ‖m n x‖ₑ ^ 2 * f x ∂μ = ∫⁻ x, ‖m n x‖ₑ ^ 2 * g x ∂μ) →
    (∀ n x, (f x ≠ 0 ∨ g x ≠ 0) → ‖m n x‖ ≤ C) →
    (∀ x, (f x ≠ 0 ∨ g x ≠ 0) → Filter.Tendsto (fun n => ‖m n x‖ₑ ^ 2) Filter.atTop (nhds (h x))) →
    ∫⁻ x, h x * f x ∂μ = ∫⁻ x, h x * g x ∂μ := by sorry
