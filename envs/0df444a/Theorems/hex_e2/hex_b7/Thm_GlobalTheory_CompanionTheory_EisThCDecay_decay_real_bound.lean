-- Prove2me | Theorems.hex_e2.hex_b7.Thm_GlobalTheory_CompanionTheory_EisThCDecay_decay_real_bound
-- name    : GlobalTheory.CompanionTheory.EisThCDecay.decay_real_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:53:39.759913+00:00
-- url     : https://prove2.me/theorems/e2b7648b-df6f-5719-8464-469b9a14eec4
-- title:
--   Eis Th CDecay: decay real bound
-- statement:
--   The Eis Th CDecay construction uses the decay real bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaSubValueZeroRapidDecay.lean#L48-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaSubValueZeroRapidDecay.lean#L48-L77

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_a5.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeNormInfCModuleSectionMul
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_3d.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailFurther
import Definitions.hex_d0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecay
import Theorems.hex_bb.hex_9e.Thm_GlobalTheory_CompanionTheory_EisRk1_decay_real_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap nonZeroDivisors Pointwise
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
  GlobalTheory.CompanionTheory.EisRk1
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisThCDecay
noncomputable section
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.EisThCDecay.decay_real_bound {A B Z t κ : ℝ} {X : ι → ℝ} {m n r : ℕ} (hA : 0 ≤ A) (hB : 0 < B)
    (hX : ∀ j, 0 < X j) (ht : 0 < t) (hκ : 0 < κ) (hZ : 0 < Z) (h₀ : ∀ j, X j / B ≤ Z)
    (h₂ : t * κ ≤ Z ^ n) :
    A * (Z ^ (Fintype.card ι * m + n * r))⁻¹ ≤
      (t ^ r)⁻¹ * (A * B ^ (Fintype.card ι * m) * (κ ^ r)⁻¹ * ∏ j, ((X j) ^ m)⁻¹) := by sorry
