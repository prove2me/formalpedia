-- Prove2me | Theorems.hex_ec.hex_b0.Thm_GlobalTheory_T_existsUnique_isLie_of_isFrame_of_QL
-- name    : GlobalTheory.T.existsUnique_isLie_of_isFrame_of_QL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:27:22.451979+00:00
-- url     : https://prove2.me/theorems/ecb0ffa8-cf85-5da0-b62d-ee47f9fd98ad
-- title:
--   T: exists Unique is Lie of is Frame of QL
-- statement:
--   The T construction uses the exists Unique is Lie of is Frame of QL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsLieStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsLieStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsLie
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_27.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsLieStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.existsUnique_isLie_of_isFrame_of_QL : ∀ (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [CommRing E] [Algebra O E], IsFrame p E (RingHom.id O) → ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d), ∀ (f : MvPowerSeries (Fin d) E), QL c.μ ⊤ f → ∃! l : G.dual.Lie, c.IsLie f l := by sorry
