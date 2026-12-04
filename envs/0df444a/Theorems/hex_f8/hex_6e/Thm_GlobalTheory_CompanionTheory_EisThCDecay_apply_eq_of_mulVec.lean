-- Prove2me | Theorems.hex_f8.hex_6e.Thm_GlobalTheory_CompanionTheory_EisThCDecay_apply_eq_of_mulVec
-- name    : GlobalTheory.CompanionTheory.EisThCDecay.apply_eq_of_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:50:45.300761+00:00
-- url     : https://prove2.me/theorems/f86ed9dc-95db-557a-9ec4-8c7a565c4913
-- title:
--   Eis Th CDecay: apply eq of mul Vec
-- statement:
--   The Eis Th CDecay construction uses the apply eq of mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaSubValueZeroRapidDecay.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaSubValueZeroRapidDecay.lean#L33-L38

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_a5.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeNormInfCModuleSectionMul
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_3d.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailFurther
import Definitions.hex_d0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecay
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

theorem GlobalTheory.CompanionTheory.EisThCDecay.apply_eq_of_mulVec (h : GL ι 𝔸[k]) (v : ι → 𝔸[k]) (j : ι) :
    v j = ∑ i, ((h⁻¹ : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) j i * ((h : Matrix ι ι 𝔸[k]) *ᵥ v) i := by sorry
