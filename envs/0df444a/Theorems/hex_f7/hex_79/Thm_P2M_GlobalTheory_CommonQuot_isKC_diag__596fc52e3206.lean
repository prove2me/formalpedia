-- Prove2me | Theorems.hex_f7.hex_79.Thm_P2M_GlobalTheory_CommonQuot_isKC_diag__596fc52e3206
-- name    : P2M_GlobalTheory_CommonQuot_isKC_diag__596fc52e3206
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:40:36.094613+00:00
-- url     : https://prove2.me/theorems/f7797ded-1ca0-5187-9225-3ab14e283283
-- title:
--   P2 M Global Theory Common Quot is KC diag  596fc52e3206: P2 M Global Theory Common Quot is KC diag  596fc52e3206
-- statement:
--   The P2 M Global Theory Common Quot is KC diag  596fc52e3206 construction uses the P2 M Global Theory Common Quot is KC diag  596fc52e3206 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L26-L30

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

theorem P2M_GlobalTheory_CommonQuot_isKC_diag__596fc52e3206 (a : Ix p q) : IsKC (Eab a a) := by sorry

alias «GlobalTheory».«CommonQuot».«isKC_diag'» := P2M_GlobalTheory_CommonQuot_isKC_diag__596fc52e3206
