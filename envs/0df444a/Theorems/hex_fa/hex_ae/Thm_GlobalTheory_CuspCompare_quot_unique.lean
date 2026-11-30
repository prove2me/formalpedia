-- Prove2me | Theorems.hex_fa.hex_ae.Thm_GlobalTheory_CuspCompare_quot_unique
-- name    : GlobalTheory.CuspCompare.quot_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:38:50.474074+00:00
-- url     : https://prove2.me/theorems/faae86ff-e0ec-5557-b781-9b0b7dd85adf
-- title:
--   Cusp Compare: quot unique
-- statement:
--   The Cusp Compare construction uses the quot unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicTransportMeasureFirst.lean#L46-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicTransportMeasureFirst.lean#L46-L137

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a6.hex_27.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TopfBasis
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsCuspHom
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentQuotientInvariantProbability
import Definitions.hex_8b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryGroupModelsEquiv
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspCompare
open MeasureTheory Matrix
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [SecondCountableTopology H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]

theorem GlobalTheory.CuspCompare.quot_unique (Γ : Subgroup H) [Countable Γ]
    (hfin : ∀ K : Set H, IsCompact K → (K ∩ (Γ : Set H)).Finite) (μ : Measure H) [μ.IsHaarMeasure]
    {C D : Set H} (hC : IsCompact C) (hDm : MeasurableSet D) (hDC : D ⊆ C) (hD : ∀ x : H, ∃! γ : Γ, γ • x ∈ D)
    (ν : Measure H) [IsFiniteMeasure ν]
    (hν : ∀ f : H → ℂ, (∀ γ ∈ Γ, ∀ y, f (γ * y) = f y) → ∀ g : H, ∫ m, f (m * g) ∂ν = ∫ m, f m ∂ν) :
    ∃ c : NNReal, ∀ f : H → ℂ, Measurable f → (∀ γ ∈ Γ, ∀ y, f (γ * y) = f y) →
      ∫ m, f m ∂ν = c • ∫ m in D, f m ∂μ := by sorry
