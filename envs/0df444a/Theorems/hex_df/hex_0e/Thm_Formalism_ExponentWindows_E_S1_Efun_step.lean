-- Prove2me | Theorems.hex_df.hex_0e.Thm_Formalism_ExponentWindows_E_S1_Efun_step
-- name    : Formalism.ExponentWindows.E.S1.Efun_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:29:34.485863+00:00
-- url     : https://prove2.me/theorems/df0e54d3-4a1e-5ea2-a068-5369bf2d5884
-- title:
--   S1: Efun step
-- statement:
--   The S1 construction uses the Efun step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L283-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L283-L292

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.S1
variable {n : ℕ} [NeZero n] (Cu : Cuts n)
variable {O : Type} [CommRing O] {B : Base O} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V) (j : ℕ) (R : ZMod n → V)

theorem Formalism.ExponentWindows.E.S1.Efun_step {i : ZMod n} (hi : i - (j : ZMod n) ∉ Cu.cuts) :
    Efun Cu L j R i = L.φ i (Efun Cu L j R (i - 1)) := by sorry
