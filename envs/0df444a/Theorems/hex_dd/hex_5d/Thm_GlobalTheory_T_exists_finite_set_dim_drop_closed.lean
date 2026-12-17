-- Prove2me | Theorems.hex_dd.hex_5d.Thm_GlobalTheory_T_exists_finite_set_dim_drop_closed
-- name    : GlobalTheory.T.exists_finite_set_dim_drop_closed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:09:44.613655+00:00
-- url     : https://prove2.me/theorems/dd5d59ff-68c9-5349-9297-fee2e77e7807
-- title:
--   T: exists finite set dim drop closed
-- statement:
--   The T construction uses the exists finite set dim drop closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteSetDimDropClosedStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteSetDimDropClosedStatement.lean#L11-L12

import Mathlib
import Definitions.hex_6c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetDimDropClosed
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_98.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetDimDropClosedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.Twist
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finite_set_dim_drop_closed : ∀ {T : Type} [TopologicalSpace T] [TopologicalSpace.NoetherianSpace T] [QuasiSober T] (Z : Set T), IsClosed Z → ∃ S : Set T, S.Finite ∧ ∀ C : Set T, IsClosed C → Disjoint S C → topologicalKrullDim (Z ∩ C : Set T) + 1 ≤ topologicalKrullDim Z := by sorry
