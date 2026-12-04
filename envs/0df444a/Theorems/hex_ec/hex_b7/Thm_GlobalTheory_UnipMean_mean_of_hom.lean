-- Prove2me | Theorems.hex_ec.hex_b7.Thm_GlobalTheory_UnipMean_mean_of_hom
-- name    : GlobalTheory.UnipMean.mean_of_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:02.836366+00:00
-- url     : https://prove2.me/theorems/ecb70e12-e205-5898-8ef8-e2d417910a65
-- title:
--   Unip Mean: mean of hom
-- statement:
--   The Unip Mean construction uses the mean of hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentRadicalMeanEqVolumeMulRationalMean.lean#L44-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentRadicalMeanEqVolumeMulRationalMean.lean#L44-L90

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_b7.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RightInvariantOfCovolume
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_40.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalMeanEqVolumeMulRationalMean
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean
variable {D : D7}

theorem GlobalTheory.UnipMean.mean_of_hom {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [Countable Γ]
    {s k : ℕ} (f : G → Mx D s k) (hf : ∀ x y, f (x * y) = f x + f y) (hfc : Continuous f)
    (hfs : Function.Surjective f) (hfΓ : ∀ γ ∈ Γ, f γ ∈ ratMx D s k)
    (κ : Measure G) [κ.IsHaarMeasure] (𝓝 : Set G) (h𝓝 : IsFundamentalDomain Γ 𝓝 κ) (hfin : κ 𝓝 ≠ ⊤)
    {μ : Measure (Mx D s k)} {𝓐 : Set (Mx D s k)} (hμ : IsCovolOne (ratMx D s k) μ 𝓐)
    (φ : Mx D s k → ℂ) (hφc : Continuous φ) (hφ : ∀ γ ∈ ratMx D s k, ∀ a, φ (γ + a) = φ a) :
    ∫ n in 𝓝, φ (f n) ∂κ = ((κ 𝓝).toReal : ℂ) * ∫ a in 𝓐, φ a ∂μ := by sorry
