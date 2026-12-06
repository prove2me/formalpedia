-- Prove2me | Theorems.hex_ed.hex_08.Thm_GlobalTheory_ClassUnfold_hasClassInt_of_hasOrbInt
-- name    : GlobalTheory.ClassUnfold.hasClassInt_of_hasOrbInt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:52:14.396493+00:00
-- url     : https://prove2.me/theorems/ed087c8f-e10b-5543-85fb-e73b02c92bab
-- title:
--   Class Unfold: has Class Int of has Orb Int
-- statement:
--   The Class Unfold construction uses the has Class Int of has Orb Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ClassTermEqVolumeMulOrbitalIntegral.lean#L14-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ClassTermEqVolumeMulOrbitalIntegral.lean#L14-L43

import Mathlib
import Definitions.hex_9c.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_NonFieldTypeVanishing
import Definitions.hex_65.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeightBruhatFundamentalDomainCentralizerStatement
import Definitions.hex_81.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TsumSubgroupConjugacyClassEqTsumWeightedStatement
import Definitions.hex_fd.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassTermConvergesOfLintegralUnfoldingEqStatement
import Definitions.hex_3c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassTermEqVolumeMulOrbitalIntegral
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.ClassUnfold

theorem GlobalTheory.ClassUnfold.hasClassInt_of_hasOrbInt : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (Γ : Subgroup H) [DiscreteTopology Γ] (γ : H), γ ∈ Γ → IsMulCommutative (cent γ) →
    ∀ (μ : Measure H) [μ.IsHaarMeasure] (dt : Measure (cent γ)) [dt.IsHaarMeasure] (𝓣 : Set (cent γ)),
    IsFundamentalDomain (Γ.subgroupOf (cent γ)) 𝓣 dt → dt 𝓣 < ⊤ →
    ∀ (f : H → ℂ) (c : ℂ), Continuous f → HasCompactSupport f → HasOrbInt μ γ dt f c →
    ∀ 𝓕 : Set H, IsFundamentalDomain Γ 𝓕 μ → GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt.HasClassInt Γ μ 𝓕 γ f (dt.real 𝓣 * c) := by sorry
