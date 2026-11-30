-- Prove2me | Theorems.hex_f3.hex_ad.Thm_GlobalTheory_HaarSectionProd_haar_exists
-- name    : GlobalTheory.HaarSectionProd.haar_exists
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:57:17.913859+00:00
-- url     : https://prove2.me/theorems/f3ad523e-744e-55f1-9800-616cee27e2bb
-- title:
--   Haar Section Prod: haar exists
-- statement:
--   The Haar Section Prod construction uses the haar exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarFrameStabilizerLocalFixerSectionProduct.lean#L38-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarFrameStabilizerLocalFixerSectionProduct.lean#L38-L126

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_01.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_Closed
import Definitions.hex_b6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSectionStatement
import Definitions.hex_de.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFlagDualBasis
import Definitions.hex_f9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTuplesTopologicalFacts
import Definitions.hex_95.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NilpotentOfStrict
import Definitions.hex_7b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarFrameStabilizerLocalFixerSectionProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.HaarSectionProd

theorem GlobalTheory.HaarSectionProd.haar_exists {G U : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    {S0 S : Subgroup G} (hS0cl : IsClosed (S0 : Set G)) (hS0S : S0 ≤ S) (t0 : U → G)
    (ht0c : Continuous t0) (ht0S : ∀ x, t0 x ∈ S) (ν : S → U) (hνc : Continuous ν)
    (hνt : ∀ s : S, ∀ s0 ∈ S0, ∀ x, (s : G) = s0 * t0 x → ν s = x)
    (hsec : ∀ s : S, (s : G) * (t0 (ν s))⁻¹ ∈ S0)
    (μ0 : Measure S0) [μ0.IsHaarMeasure]
    (hconj : ∀ s ∈ S, ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ h, f (s * (h : G) * s⁻¹) ∂μ0 = ∫⁻ h, f (h : G) ∂μ0)
    (μU : Measure U) [SigmaFinite μU] [μU.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μU]
    (hshift : ∀ s ∈ S, ∃ φ : U → U, Measurable φ ∧ μU.map φ = μU ∧
      ∀ x, s * t0 x * (t0 (φ x))⁻¹ ∈ S0) :
    ∃ μS : Measure S, μS.IsHaarMeasure ∧ ∀ h : G → ℝ≥0∞, Measurable h → ∀ t : U → G,
      (∀ x, t x * (t0 x)⁻¹ ∈ S0) →
      ∫⁻ s, h s ∂(μS.map Subtype.val) = ∫⁻ x, ∫⁻ s0, h ((s0 : G) * t x) ∂μ0 ∂μU := by sorry
