-- Prove2me | Theorems.hex_ec.hex_c7.Thm_GlobalTheory_FlagZ_Count_card_full
-- name    : GlobalTheory.FlagZ.Count.card_full
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:30:14.094684+00:00
-- url     : https://prove2.me/theorems/ecc7b991-c743-59ed-8206-e6e23dc51a9f
-- title:
--   Count: card full
-- statement:
--   The Count construction uses the card full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellVarietyDimensionCounts.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellVarietyDimensionCounts.lean#L24-L26

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_3e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellVarietyDimensionCounts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Count

theorem GlobalTheory.FlagZ.Count.card_full (ι : Type) [Fintype ι] (N : ℕ) :
    Nat.card {x : ι × Fin N × Fin N // x.2.2 < x.2.1} = dimFl ι N := by sorry
