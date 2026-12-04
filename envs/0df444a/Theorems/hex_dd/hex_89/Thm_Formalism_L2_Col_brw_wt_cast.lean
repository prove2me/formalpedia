-- Prove2me | Theorems.hex_dd.hex_89.Thm_Formalism_L2_Col_brw_wt_cast
-- name    : Formalism.L2.Col.brw_wt_cast
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:15:55.252767+00:00
-- url     : https://prove2.me/theorems/dd897295-77de-5a9e-b53b-39ee1c33a92a
-- title:
--   Col: brw wt cast
-- statement:
--   The Col construction uses the brw wt cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L46-L49

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_Columns_BrwLastNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLattices.TraceIntegrality
variable {κ : ℕ}

theorem Formalism.L2.Col.brw_wt_cast (lam : Fin (κ + 1) → ℤ) : (wt lam : ℝ) = ∑ i, (lam i : ℝ) := by sorry
