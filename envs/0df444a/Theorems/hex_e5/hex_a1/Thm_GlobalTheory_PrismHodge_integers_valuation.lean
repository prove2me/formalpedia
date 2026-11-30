-- Prove2me | Theorems.hex_e5.hex_a1.Thm_GlobalTheory_PrismHodge_integers_valuation
-- name    : GlobalTheory.PrismHodge.integers_valuation
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:23:59.80774+00:00
-- url     : https://prove2.me/theorems/e5a1635c-124a-5fc5-9dd1-e09d39ec63af
-- title:
--   Prism Hodge: integers valuation
-- statement:
--   The Prism Hodge construction uses the integers valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeAtOfPrismaticDieudonneAt.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeAtOfPrismaticDieudonneAt.lean#L26-L34

import Mathlib
import Definitions.hex_b0.hex_98.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonneAt_6d5b8d090c035a09
import Definitions.hex_a9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeAtOfPrismaticDieudonneAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal TensorProduct Coalgebra
open GlobalTheory GlobalTheory.PrismHodge
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra ℚ_[p] C]
  {O : Type} [CommRing O] [Algebra O C] (H : IsIntegers O C)
include H

theorem GlobalTheory.PrismHodge.integers_valuation [IsUltrametricDist C] :
    (NormedField.valuation (K := C)).Integers O := by sorry
