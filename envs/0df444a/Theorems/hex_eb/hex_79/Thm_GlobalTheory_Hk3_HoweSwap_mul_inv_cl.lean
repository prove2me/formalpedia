-- Prove2me | Theorems.hex_eb.hex_79.Thm_GlobalTheory_Hk3_HoweSwap_mul_inv_cl
-- name    : GlobalTheory.Hk3.HoweSwap.mul_inv_cl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:52:08.2913+00:00
-- url     : https://prove2.me/theorems/eb79653d-ad72-5bf1-95d7-076b97ff8926
-- title:
--   Howe Swap: mul inv cl
-- statement:
--   The Howe Swap construction uses the mul inv cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnramifiedLocalDualPairSwapHermitianAdjoint.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnramifiedLocalDualPairSwapHermitianAdjoint.lean#L32-L34

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_68.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedLocalDualPairSwapHermitianAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.HoweSwap
variable {L : Type} [Field L]

theorem GlobalTheory.Hk3.HoweSwap.mul_inv_cl {a : ℕ} {β : Type} (J : GL (Fin a) L) (Z : Matrix (Fin a) β L) :
    (J : Matrix (Fin a) (Fin a) L) * (((J⁻¹ : GL (Fin a) L) : Matrix (Fin a) (Fin a) L) * Z) = Z := by sorry
