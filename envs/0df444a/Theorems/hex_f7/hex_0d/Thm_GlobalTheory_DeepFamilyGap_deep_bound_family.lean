-- Prove2me | Theorems.hex_f7.hex_0d.Thm_GlobalTheory_DeepFamilyGap_deep_bound_family
-- name    : GlobalTheory.DeepFamilyGap.deep_bound_family
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:14:36.743229+00:00
-- url     : https://prove2.me/theorems/f70d7a58-2846-5514-9109-f42e7611dd9f
-- title:
--   Deep Family Gap: deep bound family
-- statement:
--   The Deep Family Gap construction uses the deep bound family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DeepPointBoundCuspidalIsometricIntertwinerFamily.lean#L118-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DeepPointBoundCuspidalIsometricIntertwinerFamily.lean#L118-L183

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_3b.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DeepKernelBound
import Definitions.hex_16.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepRegionExponents
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_a6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingReindex
import Definitions.hex_d8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentOrbitCover
import Definitions.hex_dd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountHypPAtAddQAt
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HalfTruncatedLeastLatticeSizeLeUnipotentNeighbou
import Definitions.hex_bd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepBound
import Definitions.hex_c9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesStepBoundOfCountingHypothesesStatement
import Definitions.hex_07.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepPointBoundCuspidalIsometricIntertwinerFamily
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.DeepFamilyGap

theorem GlobalTheory.DeepFamilyGap.deep_bound_family : ∀ (B : RowsAut) (Cg : ℝ) (n₀ : ℕ) (d : InfinitePlace B.I.F → ℝ) (p q : ℕ) (b : ℝ) (c : InfinitePlace B.I.F → ℝ) (x : B.I.GA) (D : ℕ) (T : Fin D → (B.Hs →L[ℂ] B.I.L2 B.μf B.fund)) (Fr : Fin D → B.Hs → B.I.GA → ℂ), 8 ≤ n₀ → 1 ≤ q → CountHyp B Cg n₀ d p q b → (∀ v, IsGauge (B.I.ε v) (c v)) → least B.I x < tauStar B q b → (∀ i, IsReps B (T i) (Fr i)) → (∀ i u, ‖T i u‖ = ‖u‖) → (∀ i u, B.I.IsCuspFn (B.I.muA B.μf) (B.I.ext (T i u))) → ‖vv B Fr (B.tens B.w) x‖ ^ 2 ≤ (2 * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.radRh B q (least B.I x) * Real.sqrt B.I.f * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.stepBe B.I.n b (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B + GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B)) ^ (16 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B) * (6 * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.stepBe B.I.n b (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B + GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B)) ^ GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B * Real.exp B.I.f * (17 * Real.sqrt B.I.n / least B.I x ^ 2) ^ (2 * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B) * (D : ℝ) * (∏ v, c v) / (B.μf (B.I.Kg B.g)).toReal := by sorry
