-- Prove2me | Theorems.hex_ea.hex_66.Thm_GlobalTheory_T_unitary_compact_preimage
-- name    : GlobalTheory.T.unitary_compact_preimage
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:15:00.982965+00:00
-- url     : https://prove2.me/theorems/ea66c977-4c83-5a8c-9d0d-64c17ed2405a
-- title:
--   T: unitary compact preimage
-- statement:
--   The T construction uses the unitary compact preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCompactPreimageStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCompactPreimageStatement.lean#L9-L10

import Mathlib
import Definitions.hex_a7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCompactPreimage
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_7f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCompactPreimageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitary_compact_preimage : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (C : Set (Matrix (Fin n) (Fin n) (AE F E))), IsCompact C → IsCompact {g : UA σ J | mat g ∈ C ∧ mat g⁻¹ ∈ C} := by sorry
