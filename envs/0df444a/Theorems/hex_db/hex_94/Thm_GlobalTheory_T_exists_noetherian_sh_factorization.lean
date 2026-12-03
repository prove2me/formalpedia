-- Prove2me | Theorems.hex_db.hex_94.Thm_GlobalTheory_T_exists_noetherian_sh_factorization
-- name    : GlobalTheory.T.exists_noetherian_sh_factorization
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:27:19.548156+00:00
-- url     : https://prove2.me/theorems/db94f2d3-9c3c-553a-bd29-aad9b76093a1
-- title:
--   T: exists noetherian sh factorization
-- statement:
--   The T construction uses the exists noetherian sh factorization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianShFactorStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianShFactorStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianShFactor
import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_bc.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianShFactorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_noetherian_sh_factorization : ∀ (R A : Type) [CommRing R] [IsNoetherianRing R] [CommRing A], SH A → ∀ b : R →+* A, ∃ (C : Type) (_ : CommRing C), IsNoetherianRing C ∧ SH C ∧ ∃ (f : R →+* C) (g : C →+* A), g.comp f = b := by sorry
