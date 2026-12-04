-- Prove2me | Theorems.hex_f6.hex_c5.Thm_GlobalTheory_AdeleCharConductor_conductor_of_scaling
-- name    : GlobalTheory.AdeleCharConductor.conductor_of_scaling
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:16:29.525238+00:00
-- url     : https://prove2.me/theorems/f6c5572a-dc03-5012-98ca-ddae1d52c270
-- title:
--   Adele Char Conductor: conductor of scaling
-- statement:
--   The Adele Char Conductor construction uses the conductor of scaling property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicCharacterFrequenciesAndConductorProduct.lean#L172-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicCharacterFrequenciesAndConductorProduct.lean#L172-L227

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPlacesEqTrace
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdeleCharConductor
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.AdeleCharConductor.conductor_of_scaling [IsTotallyReal F] {ψ : AddChar (AF F) ℂ} (h : IsCharAF F ψ) {a : F} (ha : a ≠ 0)
    (hinf : ∀ x : Ainf F, psiInf F ψ x = Complex.exp (2 * Real.pi * Complex.I *
      ((∑ w : InfinitePlace F, (w.embedding a).re *
        (InfinitePlace.Completion.extensionEmbedding w (x w)).re : ℝ) : ℂ)))
    (u : HeightOneSpectrum (𝓞 F)) (t : Fv F u) :
    (∀ s ∈ u.adicCompletionIntegers F, psiV F ψ u (t * s) = 1) ↔ Valued.v t ≤ WithZero.exp
      (FractionalIdeal.count F u (FractionalIdeal.spanSingleton (𝓞 F)⁰ a * (differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)))) := by sorry
