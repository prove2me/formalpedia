-- Prove2me | Theorems.hex_e3.hex_b0.Thm_LateralTheory_CohomologicalPurity_Hz_aeval_eq_eval_map
-- name    : LateralTheory.CohomologicalPurity.Hz.aeval_eq_eval_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:45:47.95195+00:00
-- url     : https://prove2.me/theorems/e3b0221d-f350-581a-91fe-25e176067e47
-- title:
--   Hz: aeval eq eval map
-- statement:
--   The Hz construction uses the aeval eq eval map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRootStdPf.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRootStdPf.lean#L27-L29

import Definitions.hex_34.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootPf
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.RingHom.Etale
import Definitions.hex_60.hex_e9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootStdPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz

theorem LateralTheory.CohomologicalPurity.Hz.aeval_eq_eval_map {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (p : A[X]) (x : B) :
    aeval x p = (p.map (algebraMap A B)).eval x := by sorry
