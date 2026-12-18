-- Prove2me | Theorems.hex_e0.hex_fc.Thm_GlobalTheory_Dieu_finrank_quot_kerIdeal_succ
-- name    : GlobalTheory.Dieu.finrank_quot_kerIdeal_succ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T02:25:24.987172+00:00
-- url     : https://prove2.me/theorems/e0fc53a8-e95a-5027-928b-f687cff0c114
-- title:
--   Dieu: finrank quot ker Ideal succ
-- statement:
--   The Dieu construction uses the finrank quot ker Ideal succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankQuotKernelIdealEqBeyondExponent.lean#L8-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankQuotKernelIdealEqBeyondExponent.lean#L8-L31

import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_62.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankQuotKernelIdealEqBeyondExponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
open GlobalTheory GlobalTheory.Dieu

theorem GlobalTheory.Dieu.finrank_quot_kerIdeal_succ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (G Q : PDivGroup p k)
    (m n : ℕ) (q : G ⟶ Q) (q' : Q ⟶ G) (h : q ≫ q' = (p : ℤ_[p]) ^ m • 𝟙 G) (hmn : m ≤ n) :
    Module.finrank k (G.A (n + 1) ⧸ kerIdeal (q.app (n + 1))) =
      Module.finrank k (G.A n ⧸ kerIdeal (q.app n)) := by sorry
