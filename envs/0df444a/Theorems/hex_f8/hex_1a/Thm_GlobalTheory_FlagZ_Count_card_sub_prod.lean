-- Prove2me | Theorems.hex_f8.hex_1a.Thm_GlobalTheory_FlagZ_Count_card_sub_prod
-- name    : GlobalTheory.FlagZ.Count.card_sub_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:09:40.262009+00:00
-- url     : https://prove2.me/theorems/f81a974a-3b94-5fdf-9d9a-9c856a795bbf
-- title:
--   Count: card sub prod
-- statement:
--   The Count construction uses the card sub prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellVarietyDimensionCounts.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellVarietyDimensionCounts.lean#L9-L12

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

theorem GlobalTheory.FlagZ.Count.card_sub_prod {ι β : Type} (p : β → Prop) :
    Nat.card {x : ι × β // p x.2} = Nat.card ι * Nat.card {y : β // p y} := by sorry
