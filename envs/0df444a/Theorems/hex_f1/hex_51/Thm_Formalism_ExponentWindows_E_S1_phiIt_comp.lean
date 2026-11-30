-- Prove2me | Theorems.hex_f1.hex_51.Thm_Formalism_ExponentWindows_E_S1_phiIt_comp
-- name    : Formalism.ExponentWindows.E.S1.phiIt_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:31:07.548932+00:00
-- url     : https://prove2.me/theorems/f1516931-1f58-43c6-9953-4885b2e8e755
-- title:
--   S1: phi It comp
-- statement:
--   The S1 construction uses the phi It comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L94-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L94-L101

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
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
variable (L : Lat B n V)

theorem Formalism.ExponentWindows.E.S1.phiIt_comp (i i' : ZMod n) (a b : ℕ) (h : i' = i + (a : ZMod n)) (v : V) :
    L.phiIt i' b (L.phiIt i a v) = L.phiIt i (a + b) v := by sorry
