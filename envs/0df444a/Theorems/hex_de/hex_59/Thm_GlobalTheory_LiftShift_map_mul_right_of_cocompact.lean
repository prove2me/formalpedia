-- Prove2me | Theorems.hex_de.hex_59.Thm_GlobalTheory_LiftShift_map_mul_right_of_cocompact
-- name    : GlobalTheory.LiftShift.map_mul_right_of_cocompact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:50:02.504646+00:00
-- url     : https://prove2.me/theorems/de59d990-f734-5bc7-9d11-a63bde23cb34
-- title:
--   Lift Shift: map mul right of cocompact
-- statement:
--   The Lift Shift construction uses the map mul right of cocompact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteThetaIntegralInvariantRealTranslate.lean#L15-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteThetaIntegralInvariantRealTranslate.lean#L15-L48

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteUnitaryCocompact
import Definitions.hex_08.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOnFundamentalDomain
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKOContinuousAndRatInvariant
import Definitions.hex_79.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FundamentalDomainSetIntegralMulRight
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteThetaIntegralInvariantRealTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory GlobalTheory.DefLift GlobalTheory.Chain
open scoped ComplexOrder NNReal ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftShift

theorem GlobalTheory.LiftShift.map_mul_right_of_cocompact {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [μ.IsHaarMeasure] (𝓕 C : Set G)
    (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (hC : IsCompact C)
    (hcov : ∀ h : G, ∃ γ ∈ Γ, ∃ c ∈ C, h = γ * c) (k : G) :
    Measure.map (fun g => g * k) μ = μ := by sorry
