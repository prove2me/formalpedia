-- Prove2me | Theorems.hex_e7.hex_6d.Thm_P2M_PositivityTheory_AdelicQuotientData_QuadraticTransferReal_q1__b2123c9b369c
-- name    : P2M_PositivityTheory_AdelicQuotientData_QuadraticTransferReal_q1__b2123c9b369c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:26:22.0564+00:00
-- url     : https://prove2.me/theorems/e76dfd27-97cc-57d7-a235-e2cdb90665f1
-- title:
--   P2 M Positivity Theory Adelic Quotient Data Quadratic Transfer Real q1  b2123c9b369c: P2 M Positivity Theory Adelic Quotient Data Quadratic Transfer Real q1  b2123c9b369c
-- statement:
--   The P2 M Positivity Theory Adelic Quotient Data Quadratic Transfer Real q1  b2123c9b369c construction uses the P2 M Positivity Theory Adelic Quotient Data Quadratic Transfer Real q1  b2123c9b369c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/QuadraticTransferReal.lean#L34-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/QuadraticTransferReal.lean#L34-L90

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_19.hex_55.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_QuadraticTransferReal
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.QuadraticTransferReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem P2M_PositivityTheory_AdelicQuotientData_QuadraticTransferReal_q1__b2123c9b369c (μ : Measure G) [μ.IsHaarMeasure] (ν ρ : Measure G) [SFinite ν] [SFinite ρ] (H : Set G)
    (β β₁ : G → ℝ≥0∞) (hinv : Measure.map (fun h => h⁻¹) ν = ν) (hH : ∀ᵐ h ∂ν, h ∈ H)
    (hβ : IsWt ν β) (hβ₁ : Measurable β₁) (h1 : ∀ g, ∫⁻ r, ∫⁻ h, β₁ (r⁻¹ * h * g) ∂ν ∂ρ = 1)
    (Φ : G → ℝ≥0∞) (hΦ : Measurable Φ) (hΦH : ∀ h ∈ H, ∀ g, Φ (h * g) = Φ g) :
    ∫⁻ g, Φ g ∂μ.withDensity β = ∫⁻ g, ∫⁻ r, Φ (r * g) ∂ρ ∂μ.withDensity β₁ := by sorry

alias «PositivityTheory».«AdelicQuotientData».«QuadraticTransferReal».«q1'» := P2M_PositivityTheory_AdelicQuotientData_QuadraticTransferReal_q1__b2123c9b369c
