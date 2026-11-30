-- Prove2me | Theorems.hex_f7.hex_e3.Thm_LateralTheory_CohomologicalPurity_Cl_frame_eq
-- name    : LateralTheory.CohomologicalPurity.Cl.frame_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:28:22.695172+00:00
-- url     : https://prove2.me/theorems/f7e3b182-3858-5d2b-add2-1a7c36ad64c2
-- title:
--   Cl: frame eq
-- statement:
--   The Cl construction uses the frame eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafClCut.lean#L191-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafClCut.lean#L191-L201

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
attribute [instance] Frame.cr
variable {d q : ℕ}

theorem LateralTheory.CohomologicalPurity.Cl.frame_eq [NeZero q] (hT : IsThom d (thom d)) (hC : LeafCmp) (hO : LeafOff) {P : SP d}
    (hq : IsUnit (q : Γ(P.X, ⊤))) {c} (hc : Fund q P c) (F : Frame P) (hS : Sep q (off F.B F.I) (2 * d) d) :
    F.pl q c = F.th q := by sorry
