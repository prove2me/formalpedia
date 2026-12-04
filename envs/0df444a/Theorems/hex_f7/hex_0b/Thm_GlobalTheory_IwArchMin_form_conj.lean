-- Prove2me | Theorems.hex_f7.hex_0b.Thm_GlobalTheory_IwArchMin_form_conj
-- name    : GlobalTheory.IwArchMin.form_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:01:54.951649+00:00
-- url     : https://prove2.me/theorems/f70b7aca-c7db-5598-9f41-b87243c11b86
-- title:
--   Iw Arch Min: form conj
-- statement:
--   The Iw Arch Min construction uses the form conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ArchimedeanIwasawaDecomposition.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ArchimedeanIwasawaDecomposition.lean#L50-L60

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_81.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceRealPlace
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
import Definitions.hex_08.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanIwasawaDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IwArchMin
open Matrix
variable {A : Type} [CommRing A] {n : ℕ}

theorem GlobalTheory.IwArchMin.form_conj (σ : A →+* A) (J : Matrix (Fin n) (Fin n) A) (b : GL (Fin n) A) (y z : Fin n → A) :
    (fun i => σ (((b⁻¹ : GL (Fin n) A).1 *ᵥ y) i)) ⬝ᵥ
      ((Formalism.UG.cT σ b.1 * J * b.1) *ᵥ ((b⁻¹ : GL (Fin n) A).1 *ᵥ z)) = (fun i => σ (y i)) ⬝ᵥ (J *ᵥ z) := by sorry
