-- Prove2me | Theorems.hex_ee.hex_94.Thm_GlobalTheory_CongChar_congChar_apply
-- name    : GlobalTheory.CongChar.congChar_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:47.513977+00:00
-- url     : https://prove2.me/theorems/ee94b231-18b1-4778-951c-5caff303f0d4
-- title:
--   Cong Char: cong Char apply
-- statement:
--   The Cong Char construction uses the cong Char apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCongruenceKernelTraceCharacter.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCongruenceKernelTraceCharacter.lean#L67-L73

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_72.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCongruenceKernelTraceCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
open GlobalTheory GlobalTheory.CongChar
variable {R : Type} [CommRing R] [IsDomain R] {a : ℕ} {c : R}
variable {A : Type} [AddCommGroup A]

theorem GlobalTheory.CongChar.congChar_apply (hc : c ≠ 0) (φ : R →+ A) (hφ : ∀ x, φ (c * x) = 0)
    (B : Matrix (Fin a) (Fin a) R) (g) (x : Matrix (Fin a) (Fin a) R)
    (hx : (g.1 : Matrix (Fin a) (Fin a) R) = 1 + c • x) :
    congChar hc φ hφ B g = Multiplicative.ofAdd (φ (B * x).trace) := by sorry
