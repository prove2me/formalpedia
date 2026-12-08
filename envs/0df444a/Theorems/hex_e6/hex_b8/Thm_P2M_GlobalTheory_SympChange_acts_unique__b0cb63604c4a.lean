-- Prove2me | Theorems.hex_e6.hex_b8.Thm_P2M_GlobalTheory_SympChange_acts_unique__b0cb63604c4a
-- name    : P2M_GlobalTheory_SympChange_acts_unique__b0cb63604c4a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:26:27.941287+00:00
-- url     : https://prove2.me/theorems/e6b85f3b-d3b7-5671-bf5b-74a4b877b80d
-- title:
--   P2 M Global Theory Symp Change acts unique  b0cb63604c4a: P2 M Global Theory Symp Change acts unique  b0cb63604c4a
-- statement:
--   The P2 M Global Theory Symp Change acts unique  b0cb63604c4a construction uses the P2 M Global Theory Symp Change acts unique  b0cb63604c4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxCoordinatesGoodModel.lean#L85-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxCoordinatesGoodModel.lean#L85-L96

import Mathlib
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymp
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_3a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunctionStatement
import Definitions.hex_ea.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalDarbouxCoordinatesCompareStatement
import Definitions.hex_d8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterAlmostUnramifiedStatement
import Definitions.hex_38.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGroupGeneratedByElementaryStatement
import Definitions.hex_02.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorForLeviMatrixStatement
import Definitions.hex_0f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorForUnipotentMatrixStatement
import Definitions.hex_19.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorForWeylElementStatement
import Definitions.hex_e7.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesGoodModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.SympChange
variable {F : Type} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]
variable [NumberField F]

theorem P2M_GlobalTheory_SympChange_acts_unique__b0cb63604c4a (v : Pl F) {φ φ₁ φ₂ : (κ → Fv F v) → ℂ} {R : (κ → AF F) → ℂ} (hR0 : R 0 ≠ 0)
    (hR : Rest (evFin F v) φ R) {T : ((κ → AF F) → ℂ) → (κ → AF F) → ℂ}
    (h₁ : Acts (evFin F v) T φ φ₁) (h₂ : Acts (evFin F v) T φ φ₂) : φ₁ = φ₂ := by sorry

alias «GlobalTheory».«SympChange».«acts_unique'» := P2M_GlobalTheory_SympChange_acts_unique__b0cb63604c4a
