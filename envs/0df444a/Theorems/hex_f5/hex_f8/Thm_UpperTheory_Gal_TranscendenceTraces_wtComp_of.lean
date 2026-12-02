-- Prove2me | Theorems.hex_f5.hex_f8.Thm_UpperTheory_Gal_TranscendenceTraces_wtComp_of
-- name    : UpperTheory.Gal.TranscendenceTraces.wtComp_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:26:00.753351+00:00
-- url     : https://prove2.me/theorems/f5f81e6d-36e8-5df4-9898-adb5fb54eeca
-- title:
--   Transcendence Traces: wt Comp of
-- statement:
--   The Transcendence Traces construction uses the wt Comp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PWtComp.lean#L6-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PWtComp.lean#L6-L43

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_28.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PWtComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces

theorem UpperTheory.Gal.TranscendenceTraces.wtComp_of :
    SumComp → FibFin → WtComp := by sorry
