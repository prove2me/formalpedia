-- Prove2me | Theorems.hex_e3.hex_72.Thm_Formalism_L2_Col_HCCloud_ext
-- name    : Formalism.L2.Col.HCCloud.ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:46:13.602865+00:00
-- url     : https://prove2.me/theorems/e3727a96-f375-5769-ad2b-8a856403fabb
-- title:
--   HCCloud: ext
-- statement:
--   The HCCloud construction uses the ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L137-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L137-L145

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
variable {W}

theorem Formalism.L2.Col.HCCloud.ext {u : Pr.Word} {S : ℝ} (h : HCCloud W u S) (τ : X.Tau) (hτ : τ ∉ W.tops) :
    -(1 / 2 : ℝ) ≤ (((W.hc u τ).u (kLast R) : ℚ) : ℝ) ∧ (((W.hc u τ).u (kFirst R) : ℚ) : ℝ) ≤ 3 * S := by sorry
