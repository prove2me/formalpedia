-- Prove2me | Theorems.hex_fc.hex_eb.Thm_GlobalTheory_QuotientCardinalityFinrank_card_ringOfIntegers_quot
-- name    : GlobalTheory.QuotientCardinalityFinrank.card_ringOfIntegers_quot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T03:49:29.358405+00:00
-- url     : https://prove2.me/theorems/fcebf1f5-2899-5bf3-ae73-5cd7a50b0aef
-- title:
--   Quotient Cardinality Finrank: card ring Of Integers quot
-- statement:
--   The Quotient Cardinality Finrank construction uses the card ring Of Integers quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RemainderTermSummable.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RemainderTermSummable.lean#L73-L78

import Mathlib
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberFieldStatement
import Definitions.hex_87.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIsAlgClosedStatement
import Definitions.hex_4f.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RemainderTermSummable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
open scoped TensorProduct
open GlobalTheory GlobalTheory.QuotientCardinalityFinrank

theorem GlobalTheory.QuotientCardinalityFinrank.card_ringOfIntegers_quot (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Nat.card (𝓞 K ⧸ Ideal.span {((n : ℕ) : 𝓞 K)}) = n ^ Module.finrank ℚ K := by sorry
