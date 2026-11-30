-- Prove2me | Theorems.hex_fa.hex_4b.Thm_LateralTheory_CohomologicalPurity_Hz_std_decomp
-- name    : LateralTheory.CohomologicalPurity.Hz.std_decomp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:45:50.444334+00:00
-- url     : https://prove2.me/theorems/fa4be4f0-76f9-5aa2-ae83-04b2515783d4
-- title:
--   Hz: std decomp
-- statement:
--   The Hz construction uses the std decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRootStdPf.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRootStdPf.lean#L10-L14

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

theorem LateralTheory.CohomologicalPurity.Hz.std_decomp {A : Type} [CommRing A] (f : A[X]) (a : A) :
    f = (X - C a) * (f /ₘ (X - C a)) + C (f.eval a) := by sorry
