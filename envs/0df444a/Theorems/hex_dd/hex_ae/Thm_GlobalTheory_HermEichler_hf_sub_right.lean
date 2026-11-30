-- Prove2me | Theorems.hex_dd.hex_ae.Thm_GlobalTheory_HermEichler_hf_sub_right
-- name    : GlobalTheory.HermEichler.hf_sub_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:57:41.215828+00:00
-- url     : https://prove2.me/theorems/ddae47e4-23e3-44db-b865-77eb7ed75bb3
-- title:
--   Herm Eichler: hf sub right
-- statement:
--   The Herm Eichler construction uses the hf sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L47-L50

import Mathlib
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HermEichler
variable {R : Type} [CommRing R] (c : R →+* R) {n m : ℕ} (J : Matrix (Fin n) (Fin n) R)

theorem GlobalTheory.HermEichler.hf_sub_right (v w w' : Fin n → R) : hf c J v (w - w') = hf c J v w - hf c J v w' := by sorry
