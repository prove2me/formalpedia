-- Prove2me | Theorems.hex_f6.hex_fa.Thm_GlobalTheory_LKMid_Pair_mark_unique
-- name    : GlobalTheory.LKMid.Pair.mark_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:50:25.606298+00:00
-- url     : https://prove2.me/theorems/f6fa70fa-5af4-44c6-90b3-20ee5d7b733a
-- title:
--   Pair: mark unique
-- statement:
--   The Pair construction uses the mark unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DotConjTransposeMulMul.lean#L16-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DotConjTransposeMulMul.lean#L16-L56

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_a4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruentStatement
import Definitions.hex_8e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairHermitianFormInvertibleSimilitudeStatement
import Definitions.hex_cc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkNormSqEqSimilitudeFactorStatement
import Definitions.hex_4c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormNegOnOrthogonalOfPositiveIndexOneStatement
import Definitions.hex_78.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DotConjTransposeMulMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid GlobalTheory.LKMid.Pair

theorem GlobalTheory.LKMid.Pair.mark_unique : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (P : Pair G) (μ μ' : ℂ), G.a = 1 →
    P.Mark μ → P.Mark μ' → μ = μ' := by sorry
