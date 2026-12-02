-- Prove2me | Theorems.hex_fc.hex_c5.Thm_LateralTheory_E_TruncBijPf_pull_mk
-- name    : LateralTheory.E.TruncBijPf.pull_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T16:03:36.227077+00:00
-- url     : https://prove2.me/theorems/fcc5a8b7-0838-5247-894a-25ea7fc1fe80
-- title:
--   Trunc Bij Pf: pull mk
-- statement:
--   The Trunc Bij Pf construction uses the pull mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncBijPf.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncBijPf.lean#L52-L55

import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
import Definitions.hex_a9.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_TruncBijPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.TruncBijPf

theorem LateralTheory.E.TruncBijPf.pull_mk (R : Type) [CommRing R] (F : Shv R) {K K' : Cx R} (g : K ⟶ K') (m : ℤ) (x : Cocycle K' (res R F) m) :
    ∃ y : Cocycle K (res R F) m, HK.pull R g F m (CohomologyClass.mk x) = CohomologyClass.mk y ∧
      (y : Cochain K (res R F) m) = preC g (x : Cochain K' (res R F) m) := by sorry
