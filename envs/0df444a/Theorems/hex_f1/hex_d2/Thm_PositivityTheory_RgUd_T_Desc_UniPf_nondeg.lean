-- Prove2me | Theorems.hex_f1.hex_d2.Thm_PositivityTheory_RgUd_T_Desc_UniPf_nondeg
-- name    : PositivityTheory.RgUd.T.Desc.UniPf.nondeg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:41:53.396777+00:00
-- url     : https://prove2.me/theorems/f1d20232-5c94-57b8-a243-c4e454908d6d
-- title:
--   Uni Pf: nondeg
-- statement:
--   The Uni Pf construction uses the nondeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/CommutingInverses/InvCommOfComm.lean#L75-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/CommutingInverses/InvCommOfComm.lean#L75-L96

import Definitions.hex_4d.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_LocStep
import Definitions.hex_e4.hex_c0.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_CommutingInverses_InvCommOfComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.UniPf
open PositivityTheory.RgUd.T

theorem PositivityTheory.RgUd.T.Desc.UniPf.nondeg {n : ℕ} {k : Type} [Field k] [CharZero k] (Z : Subalgebra k (Matrix (Fin n) (Fin n) k))
    (hZ : CR Z) (x : Matrix (Fin n) (Fin n) k)
    (hx : x ∈ Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k)))
    (h0 : ∀ y ∈ Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k)), trace (x * y) = 0) :
    x = 0 := by sorry
