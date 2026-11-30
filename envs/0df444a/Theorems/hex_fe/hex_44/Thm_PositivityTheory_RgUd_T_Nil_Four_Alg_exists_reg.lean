-- Prove2me | Theorems.hex_fe.hex_44.Thm_PositivityTheory_RgUd_T_Nil_Four_Alg_exists_reg
-- name    : PositivityTheory.RgUd.T.Nil.Four.Alg.exists_reg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:01:42.525633+00:00
-- url     : https://prove2.me/theorems/fe44ec25-353b-591f-904c-0083fa051b59
-- title:
--   Alg: exists reg
-- statement:
--   The Alg construction uses the exists reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/FourierTransforms/IsSemisimpleRing.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/FourierTransforms/IsSemisimpleRing.lean#L13-L29

import Definitions.hex_28.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_CompP
import Definitions.hex_28.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_IsSemisimpleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four PositivityTheory.RgUd.T.Nil.Four.Alg
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four
variable {k : Type} [Field k] {n : ℕ}

theorem PositivityTheory.RgUd.T.Nil.Four.Alg.exists_reg {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [IsSemisimpleModule R M]
    (f : M →ₗ[R] M) : ∃ g : M →ₗ[R] M, f ∘ₗ g ∘ₗ f = f := by sorry
