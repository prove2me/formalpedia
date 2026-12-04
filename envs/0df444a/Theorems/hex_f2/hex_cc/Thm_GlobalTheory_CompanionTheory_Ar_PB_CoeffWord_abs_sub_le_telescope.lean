-- Prove2me | Theorems.hex_f2.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_PB_CoeffWord_abs_sub_le_telescope
-- name    : GlobalTheory.CompanionTheory.Ar.PB.CoeffWord.abs_sub_le_telescope
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:37:47.779005+00:00
-- url     : https://prove2.me/theorems/f2cca6da-6a22-5504-a4ee-803fe097aebc
-- title:
--   Coeff Word: abs sub le telescope
-- statement:
--   The Coeff Word construction uses the abs sub le telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RealisationHeightIndependence.lean#L68-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RealisationHeightIndependence.lean#L68-L130

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_35.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionVerticalPerturbationBoundStatement
import Definitions.hex_9a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralLogNormRatEqBaseStatement
import Definitions.hex_63.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPotentialDegreeCompatibilityStatement
import Definitions.hex_d7.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogNormIntegralVerticalInvarianceStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_ee.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationHeightIndependence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.CoeffWord.abs_sub_le_telescope (II : IntersectionSystem) (hII : IsFullIntersectionSystem II)
    {P : Ideal (MRing ι)} {D : ℕ} (hP : IsArithVar P (D + 1)) (A B : Fin (D + 1) → HermLine ι)
    (hA : ∀ j, IsSmoothHerm (A j)) (hB : ∀ j, IsSmoothHerm (B j)) (M : ℝ)
    (h : ∀ (k : Fin (D + 1)) (E : Fin D → HermLine ι), (∀ i, ∃ r, E i = A r ∨ E i = B r) →
      |II K ι P (D + 1) (Fin.snoc E (A k)) - II K ι P (D + 1) (Fin.snoc E (B k))| ≤ M) :
    |II K ι P (D + 1) A - II K ι P (D + 1) B| ≤ ((D : ℝ) + 1) * M := by sorry
