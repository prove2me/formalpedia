-- Prove2me | Theorems.hex_f2.hex_32.Thm_GlobalTheory_OneVectorMean_test_eq_term
-- name    : GlobalTheory.OneVectorMean.test_eq_term
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:48:35.368318+00:00
-- url     : https://prove2.me/theorems/f2322277-fc27-5126-9290-047a7e4bb4dc
-- title:
--   One Vector Mean: test eq term
-- statement:
--   The One Vector Mean construction uses the test eq term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelMeanCcOfOneVectorCc.lean#L222-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelMeanCcOfOneVectorCc.lean#L222-L252

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_dc.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelMeanOfWeilSiegel
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureGaussian
import Definitions.hex_69.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmEulerProductDiscrUnramified
import Definitions.hex_d7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsOrthComplementOfUnitVectorAtRealPlace
import Definitions.hex_22.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnramifiedAdditiveCharacterConductor
import Definitions.hex_43.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ArchimedeanDensityProductTestFunctionAtSignStatement
import Definitions.hex_8f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousDensitySelfDualLatticeIndicatorAtUnitStatement
import Definitions.hex_1a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelMeanCcOfOneVectorCc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_67.hex_88.Thm_GlobalTheory_SiegelWeilMean_test_eq_term

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Count GlobalTheory.GaussMean
open Formalism.MainNotions.S (AutInst uMat)
open scoped TensorProduct Pointwise Topology
noncomputable section
open GlobalTheory GlobalTheory.OneVectorMean
variable (I : AutInst) (φ : InfinitePlace I.F → (Fin I.n → ℂ) → ℝ)

theorem GlobalTheory.OneVectorMean.test_eq_term (θ : InfinitePlace I.F → (Ainf I.F ⊗[I.F] I.E →+* ℂ))
    (hθ : ∀ v, Formalism.MainNotions.StandardLattice.IsInfEmb (I.φ v) (θ v)) (T : HA (AF I.F) I.cm.sig I.J ≃ₜ* I.GA)
    (hf : ∀ h, I.fmat (T h).2 = (Formalism.MainNotions.StandardLattice.finMat I.cm.sig I.J h).map (Algebra.TensorProduct.comm I.F _ _))
    (hi : ∀ v h, uMat ((T h).1 v) = (I.P v)⁻¹ * Formalism.MainNotions.StandardLattice.infMat I.cm.sig I.J (θ v) h * I.P v)
    (h : HA (AF I.F) I.cm.sig I.J) (X : Fin 1 → Fin I.n → I.E) :
    ((∏ v, φ v ((I.P v)⁻¹ *ᵥ fun i => θ v (projInf (h⁻¹ • ratTup (F := I.F) (AF I.F) X) 0 i)) : ℝ) : ℂ) *
      {Y : Fin 1 → Fin I.n → Af I.F ⊗[I.F] I.E | Y 0 ∈ Formalism.MainNotions.StandardLattice.latHat I.F I.E (I.L : Set (Fin I.n → I.E))}.indicator
        (1 : (Fin 1 → Fin I.n → Af I.F ⊗[I.F] I.E) → ℂ) (projFin (h⁻¹ • ratTup (F := I.F) (AF I.F) X)) =
      (term I φ (T h) (X 0) : ℂ) := by sorry
