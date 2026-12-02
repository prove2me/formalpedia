-- Prove2me | Theorems.hex_fb.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoCovol_gram_tower
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.IsoCovol.gram_tower
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T17:26:45.933431+00:00
-- url     : https://prove2.me/theorems/fb197e4e-2d92-5fff-b50f-27aecfcbfaf6
-- title:
--   Iso Covol: gram tower
-- statement:
--   The Iso Covol construction uses the gram tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsotropicSublatticeGramDeterminant.lean#L48-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsotropicSublatticeGramDeterminant.lean#L48-L72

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
import Theorems.hex_d7.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_gram_tower_4772cca7bf9b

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

theorem GlobalTheory.CompanionTheory.Ar.Cusp.IsoCovol.gram_tower (R : RiemLat E g Λ) {I : Submodule (𝓞 E) Λ} (hI : IsIsoSub R.form I) {ρ : ℕ} {v : Fin ρ → Λ}
    (hv : ∀ a, v a ∈ I) (hli : LinearIndependent (𝓞 E) v) [DecidableEq (E →+* ℂ)] :
    Complex.ofRealHom.mapMatrix (Matrix.of fun p q =>
        (R.ip (R.P (towerZBasis hli p : Λ)) (R.P (towerZBasis hli q : Λ))).re) =
      ((1 : Matrix (Fin ρ) (Fin ρ) ℂ) ⊗ₖ (basisMatrix E)ᵀ)ᴴ *
        blockDiagonal (fun s : E →+* ℂ => R.gram fun a => eigComp R.B (s.comp (algebraMap (𝓞 E) E)) (R.P (v a))) *
        ((1 : Matrix (Fin ρ) (Fin ρ) ℂ) ⊗ₖ (basisMatrix E)ᵀ) := by sorry
