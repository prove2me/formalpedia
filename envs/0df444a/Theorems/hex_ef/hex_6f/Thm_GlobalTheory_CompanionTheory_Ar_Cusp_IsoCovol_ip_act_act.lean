-- Prove2me | Theorems.hex_ef.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoCovol_ip_act_act
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.IsoCovol.ip_act_act
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T17:26:25.964532+00:00
-- url     : https://prove2.me/theorems/ef6f12ec-ed32-50c4-9180-9b3bd702d2ba
-- title:
--   Iso Covol: ip act act
-- statement:
--   The Iso Covol construction uses the ip act act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsotropicSublatticeGramDeterminant.lean#L21-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsotropicSublatticeGramDeterminant.lean#L21-L40

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_7f.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CardZBasisEqMulFinrank
import Definitions.hex_27.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspDataOfFamily
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_2f.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeGramDeterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open NumberField.ComplexEmbedding GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin
open scoped Kronecker ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.IsoCovol
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.IsoCovol.ip_act_act (R : RiemLat E g Λ) (ω ω' : 𝓞 E) (x y : Fin g → ℂ) :
    R.ip (R.B ω x) (R.B ω' y) = ∑ s : E →+* ℂ, star (s (algebraMap (𝓞 E) E ω)) *
      R.ip (eigComp R.B (s.comp (algebraMap (𝓞 E) E)) x) (eigComp R.B (s.comp (algebraMap (𝓞 E) E)) y) *
      s (algebraMap (𝓞 E) E ω') := by sorry
