-- Prove2me | Theorems.hex_ee.hex_8f.Thm_GlobalTheory_FlagZ_Count_card_block
-- name    : GlobalTheory.FlagZ.Count.card_block
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:30:19.306801+00:00
-- url     : https://prove2.me/theorems/ee8f895d-73a9-5e72-977f-a541f04e75f1
-- title:
--   Count: card block
-- statement:
--   The Count construction uses the card block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellVarietyDimensionCounts.lean#L28-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellVarietyDimensionCounts.lean#L28-L40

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

theorem GlobalTheory.FlagZ.Count.card_block (N : ℕ) (j : Fin (N + 1)) :
    Nat.card {y : Fin N × Fin N // (y.2 : ℕ) < j ∧ (j : ℕ) ≤ y.1} = j * (N - j) := by sorry
