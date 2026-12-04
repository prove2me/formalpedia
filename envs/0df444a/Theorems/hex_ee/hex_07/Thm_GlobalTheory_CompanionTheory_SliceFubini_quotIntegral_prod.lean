-- Prove2me | Theorems.hex_ee.hex_07.Thm_GlobalTheory_CompanionTheory_SliceFubini_quotIntegral_prod
-- name    : GlobalTheory.CompanionTheory.SliceFubini.quotIntegral_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:53:50.788598+00:00
-- url     : https://prove2.me/theorems/ee070ad0-529e-5c71-87ff-e25dc7bf6fed
-- title:
--   Slice Fubini: quot Integral prod
-- statement:
--   The Slice Fubini construction uses the quot Integral prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsQuotNormaliserIndicator.lean#L98-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsQuotNormaliserIndicator.lean#L98-L191

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_39.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwConjOfIsTest
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_50.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMahlerBound
import Definitions.hex_d7.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsQuotNormaliserIndicator
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Set
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SliceFubini
variable {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [T2Space G₁]
  [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [T2Space G₂]
  [SecondCountableTopology G₂] [MeasurableSpace G₂] [BorelSpace G₂]

theorem GlobalTheory.CompanionTheory.SliceFubini.quotIntegral_prod {μ₁ : Measure G₁} [μ₁.IsMulLeftInvariant] [SFinite μ₁]
    {μ₂ : Measure G₂} [μ₂.IsMulLeftInvariant] [SFinite μ₂]
    (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) [Countable H₁] [Countable H₂] [DiscreteTopology H₁]
    [DiscreteTopology H₂] {F : G₁ × G₂ → ℂ} (hF : Measurable F)
    (i₁ : ∀ h ∈ H₁, ∀ x y, F (h * x, y) = F (x, y)) (i₂ : ∀ h ∈ H₂, ∀ x y, F (x, h * y) = F (x, y))
    {M : ℝ} (hM : ∀ z, ‖F z‖ ≤ M) {S₁ : Set G₁} {S₂ : Set G₂} (m₁ : MeasurableSet S₁)
    (m₂ : MeasurableSet S₂) (f₁ : μ₁ S₁ ≠ ∞) (f₂ : μ₂ S₂ ≠ ∞)
    (hS : ∀ x y, F (x, y) ≠ 0 → (∃ h : H₁, (h : G₁)⁻¹ * x ∈ S₁) ∧ ∃ h : H₂, (h : G₂)⁻¹ * y ∈ S₂) :
    quotIntegral (μ₁.prod μ₂) (H₁.prod H₂) Measure.count F =
        quotIntegral μ₂ H₂ Measure.count (fun y => quotIntegral μ₁ H₁ Measure.count fun x => F (x, y)) ∧
      quotIntegral (μ₁.prod μ₂) (H₁.prod H₂) Measure.count F =
        quotIntegral μ₁ H₁ Measure.count (fun x => quotIntegral μ₂ H₂ Measure.count fun y => F (x, y)) := by sorry
