-- Prove2me | Theorems.hex_fc.hex_90.Thm_LateralTheory_E_LeafTensQIsoPf_LeafTensQIso_of
-- name    : LateralTheory.E.LeafTensQIsoPf.LeafTensQIso_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:57:02.420214+00:00
-- url     : https://prove2.me/theorems/fc90955b-38cd-5985-889f-803d15bc9d67
-- title:
--   Leaf Tens QIso Pf: Leaf Tens QIso of
-- statement:
--   The Leaf Tens QIso Pf construction uses the Leaf Tens QIso of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensQIsoPf.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensQIsoPf.lean#L31-L35

import Definitions.hex_b6.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_LeafExtTensPf
import Definitions.hex_f8.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTensQIsoPf

theorem LateralTheory.E.LeafTensQIsoPf.LeafTensQIso_of (hgen : LeafTensQIsoGen) (hinj : LeafSecInj) (hflat : LeafZModInjFlat) :
    LateralTheory.E.LeafExtTensPf.LeafTensQIso := by sorry
