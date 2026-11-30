-- Prove2me | Theorems.hex_e2.hex_bb.Thm_GlobalTheory_EtC_exists_finset_mem_firstAndFinite
-- name    : GlobalTheory.EtC.exists_finset_mem_firstAndFinite
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:44:10.181718+00:00
-- url     : https://prove2.me/theorems/e2bb16ff-a903-51b3-8ac8-65433604ba78
-- title:
--   Et C: exists finset mem first And Finite
-- statement:
--   The Et C construction uses the exists finset mem first And Finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinsetMemTensorPowerFirstFactorAdjoinFinse.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinsetMemTensorPowerFirstFactorAdjoinFinse.lean#L29-L44

import Mathlib
import Definitions.hex_74.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstAndFinite
import Definitions.hex_06.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetMemTensorPowerFirstFactorAdjoinFinse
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
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.exists_finset_mem_firstAndFinite (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (k : ℕ)
    (x : PiTensorProduct R (fun _ : Fin (k + 1) => A)) : ∃ F : Finset A, x ∈ firstAndFinite R A k F := by sorry
