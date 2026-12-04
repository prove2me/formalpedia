-- Prove2me | Theorems.hex_f3.hex_09.Thm_GlobalTheory_SnMass_Inhab_exists_model
-- name    : GlobalTheory.SnMass.Inhab.exists_model
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:58:34.750657+00:00
-- url     : https://prove2.me/theorems/f309df4e-01a1-5d15-bc11-f38b8bde0be6
-- title:
--   Inhab: exists model
-- statement:
--   The Inhab construction uses the exists model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumPlacesEqTrace.lean#L236-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumPlacesEqTrace.lean#L236-L276

import Mathlib
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_d6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnitaryAdelicVolumeMeasure
import Definitions.hex_ac.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FundamentalDomainUnitaryAdelicExistsMeasureEq
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanEqTopOfSelfDual
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPlacesEqTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants GlobalTheory.SgAlg GlobalTheory.SgGlob
open Formalism.MainNotions.S (IsHaarOn)
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.Inhab
open Formalism.BasicNotions

theorem GlobalTheory.SnMass.Inhab.exists_model (k r : ℕ) : ∃ (P Q : ℕ) (C : Matrix (Fin P ⊕ Fin Q) (Fin (2 * r + k + 1)) ℂ)
    (D : Matrix (Fin (2 * r + k + 1)) (Fin P ⊕ Fin Q) ℂ) (φ : UpqT P Q → Mt k r),
    Cᴴ * Formalism.UG.Jpq P Q * C = Hpk k r ∧ C * D = 1 ∧ D * C = 1 ∧ (∀ g, Matrix.of (φ g) = D * UpqT.mat g * C) ∧
    MeasurableEmbedding φ ∧ (∀ x, x ∈ Set.range φ ↔ Matrix.of x ∈ UH (Hpk k r)) ∧
    ∀ g, Measurable (lmulM (Matrix.of (φ g))) ∧ Function.Injective (lmulM (Matrix.of (φ g))) ∧
      ∀ u, lmulM (Matrix.of (φ g)) (φ u) = φ (g * u) := by sorry
