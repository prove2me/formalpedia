-- Prove2me | Theorems.hex_e3.hex_f4.Thm_GlobalTheory_ClassFin_exists_ringEquiv_ne_of_transcendental
-- name    : GlobalTheory.ClassFin.exists_ringEquiv_ne_of_transcendental
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:57:21.658661+00:00
-- url     : https://prove2.me/theorems/e3f4b500-3195-4021-8920-7d9701cf58c8
-- title:
--   Class Fin: exists ring Equiv ne of transcendental
-- statement:
--   The Class Fin construction uses the exists ring Equiv ne of transcendental property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRingEquivNeOfTranscendental.lean#L8-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRingEquivNeOfTranscendental.lean#L8-L41

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_33.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRingEquivNeOfTranscendental
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.exists_ringEquiv_ne_of_transcendental :
    ∀ z : ℂ, Transcendental ℚ z → ∃ σ : ℂ ≃+* ℂ, σ z ≠ z := by sorry
