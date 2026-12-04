-- Prove2me | Theorems.hex_e7.hex_79.Thm_P2M_GlobalTheory_PerfdLat_HodgeTateBal_isSMulRegular_mu__16b3d7f73b01
-- name    : P2M_GlobalTheory_PerfdLat_HodgeTateBal_isSMulRegular_mu__16b3d7f73b01
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:15.431842+00:00
-- url     : https://prove2.me/theorems/e779ad2f-77e4-51eb-b5a8-42b4bac87e1e
-- title:
--   P2 M Global Theory Perfd Lat Hodge Tate Bal is SMul Regular mu  16b3d7f73b01: P2 M Global Theory Perfd Lat Hodge Tate Bal is SMul Regular mu  16b3d7f73b01
-- statement:
--   The P2 M Global Theory Perfd Lat Hodge Tate Bal is SMul Regular mu  16b3d7f73b01 construction uses the P2 M Global Theory Perfd Lat Hodge Tate Bal is SMul Regular mu  16b3d7f73b01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfCompEqSmul.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfCompEqSmul.lean#L68-L76

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.HodgeTateBal
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_PerfdLat_HodgeTateBal_isSMulRegular_mu__16b3d7f73b01 (S : CycPerfd p) : IsSMulRegular (Ainf p S.R) (Sandwich.mu S.ε) := by sorry

alias «GlobalTheory».«PerfdLat».«HodgeTateBal».«isSMulRegular_mu'» := P2M_GlobalTheory_PerfdLat_HodgeTateBal_isSMulRegular_mu__16b3d7f73b01
