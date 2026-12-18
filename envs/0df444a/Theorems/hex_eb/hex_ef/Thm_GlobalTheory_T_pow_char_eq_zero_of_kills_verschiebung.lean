-- Prove2me | Theorems.hex_eb.hex_ef.Thm_GlobalTheory_T_pow_char_eq_zero_of_kills_verschiebung
-- name    : GlobalTheory.T.pow_char_eq_zero_of_kills_verschiebung
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:27:55.217497+00:00
-- url     : https://prove2.me/theorems/ebeff440-1402-5df8-8b67-e1579ce7ef30
-- title:
--   T: pow char eq zero of kills verschiebung
-- statement:
--   The T construction uses the pow char eq zero of kills verschiebung property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowCharEqZeroOfKillsVerschiebungStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowCharEqZeroOfKillsVerschiebungStatement.lean#L9-L10

import Mathlib
import Definitions.hex_57.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowCharEqZeroOfKillsVerschiebung
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_71.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowCharEqZeroOfKillsVerschiebungStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pow_char_eq_zero_of_kills_verschiebung : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (h : (p : R) = 0) (G : PDivGroup p R) (n : ℕ) (χ : CartierDual R ((frobTwist h G).A n)), (∀ a : G.A n, χ ((verschiebung h G).app n a) = 0) → χ ^ p = 0 := by sorry
