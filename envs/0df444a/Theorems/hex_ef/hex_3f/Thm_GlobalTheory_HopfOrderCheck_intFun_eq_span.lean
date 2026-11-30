-- Prove2me | Theorems.hex_ef.hex_3f.Thm_GlobalTheory_HopfOrderCheck_intFun_eq_span
-- name    : GlobalTheory.HopfOrderCheck.intFun_eq_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:37:01.270544+00:00
-- url     : https://prove2.me/theorems/ef3f58f1-3d4c-557b-815a-9f93b8f2a10e
-- title:
--   Hopf Order Check: int Fun eq span
-- statement:
--   The Hopf Order Check construction uses the int Fun eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/UpperHalfSurvey/HasColenNotUniqueWithoutGuard.lean#L38-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/UpperHalfSurvey/HasColenNotUniqueWithoutGuard.lean#L38-L50

import Mathlib
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_HasColenNotUniqueWithoutGuard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HopfOrderCheck
open ReciprocityTheory.PGsh.L2
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]

theorem GlobalTheory.HopfOrderCheck.intFun_eq_span {X : Type} [Fintype X] [DecidableEq X] :
    intFun (C := C) R X = Submodule.span R (Set.range fun j x => (1 : Matrix X X C) x j) := by sorry
