-- Prove2me | Theorems.hex_e9.hex_15.Thm_GlobalTheory_EtC_tprod_eq_prod_singleAlgHom
-- name    : GlobalTheory.EtC.tprod_eq_prod_singleAlgHom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:11.125298+00:00
-- url     : https://prove2.me/theorems/e915d568-67e4-5004-96d6-102efc47eb86
-- title:
--   Et C: tprod eq prod single Alg Hom
-- statement:
--   The Et C construction uses the tprod eq prod single Alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinsetMemTensorPowerFirstFactorAdjoinFinse.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinsetMemTensorPowerFirstFactorAdjoinFinse.lean#L17-L27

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

theorem GlobalTheory.EtC.tprod_eq_prod_singleAlgHom (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (k : ℕ)
    (f : Fin (k + 1) → A) :
    PiTensorProduct.tprod R f = ∏ i, PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Fin (k + 1) => A) i (f i) := by sorry
