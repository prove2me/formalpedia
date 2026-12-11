-- Prove2me | Theorems.hex_e9.hex_8f.Thm_GlobalTheory_FormalOrigin_TaylorRingHom_eq_zero_iff_succ
-- name    : GlobalTheory.FormalOrigin.TaylorRingHom.eq_zero_iff_succ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T17:11:09.902484+00:00
-- url     : https://prove2.me/theorems/e98f4d19-edec-5f1e-962c-e7a551fb5494
-- title:
--   Taylor Ring Hom: eq zero iff succ
-- statement:
--   The Taylor Ring Hom construction uses the eq zero iff succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorIsRingHom.lean#L109-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorIsRingHom.lean#L109-L118

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_bf.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationEqIteratePrimeCharP
import Definitions.hex_b2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin
noncomputable section
open GlobalTheory GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.TaylorRingHom
open Finset

theorem GlobalTheory.FormalOrigin.TaylorRingHom.eq_zero_iff_succ {n : ℕ} (α : Fin (n+1) →₀ ℕ) : α = 0 ↔ α 0 = 0 ∧ α.tail = 0 := by sorry
