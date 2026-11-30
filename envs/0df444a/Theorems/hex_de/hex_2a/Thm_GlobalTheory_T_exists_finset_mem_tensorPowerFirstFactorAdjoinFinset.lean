-- Prove2me | Theorems.hex_de.hex_2a.Thm_GlobalTheory_T_exists_finset_mem_tensorPowerFirstFactorAdjoinFinset
-- name    : GlobalTheory.T.exists_finset_mem_tensorPowerFirstFactorAdjoinFinset
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:46:06.346946+00:00
-- url     : https://prove2.me/theorems/de2afabd-5868-5f02-974c-be5b8e0134ca
-- title:
--   T: exists finset mem tensor Power First Factor Adjoin Finset
-- statement:
--   The T construction uses the exists finset mem tensor Power First Factor Adjoin Finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinsetMemTensorPowerFirstFactorAdjoinFinseStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinsetMemTensorPowerFirstFactorAdjoinFinseStatement.lean#L8-L9

import Mathlib
import Definitions.hex_06.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetMemTensorPowerFirstFactorAdjoinFinse
import Mathlib
import Definitions.hex_74.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstAndFinite
import Definitions.hex_a8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetMemTensorPowerFirstFactorAdjoinFinseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finset_mem_tensorPowerFirstFactorAdjoinFinset : ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (k : ℕ) (x : PiTensorProduct R (fun _ : Fin (k + 1) => A)), ∃ F : Finset A, x ∈ firstAndFinite R A k F := by sorry
