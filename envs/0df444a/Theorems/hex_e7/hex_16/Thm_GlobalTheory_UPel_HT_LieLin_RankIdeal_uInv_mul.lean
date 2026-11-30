-- Prove2me | Theorems.hex_e7.hex_16.Thm_GlobalTheory_UPel_HT_LieLin_RankIdeal_uInv_mul
-- name    : GlobalTheory.UPel.HT.LieLin.RankIdeal.uInv_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:02:19.547748+00:00
-- url     : https://prove2.me/theorems/e71663ac-7fa8-5235-8578-5f24f0989690
-- title:
--   Rank Ideal: u Inv mul
-- statement:
--   The Rank Ideal construction uses the u Inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitTwoMulRhoSubTr.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitTwoMulRhoSubTr.lean#L34-L35

import Mathlib
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatActApply
import Definitions.hex_5e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitTwoMulRhoSubTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin GlobalTheory.UPel.HT.LieLin.RankIdeal
open NumberField
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R]

theorem GlobalTheory.UPel.HT.LieLin.RankIdeal.uInv_mul (b : Base D R) : uInv b * (2 * b.ρ - (D.tr : R)) = 1 := by sorry
