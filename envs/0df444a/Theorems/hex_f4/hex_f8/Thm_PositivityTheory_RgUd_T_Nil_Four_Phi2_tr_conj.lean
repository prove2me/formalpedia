-- Prove2me | Theorems.hex_f4.hex_f8.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_tr_conj
-- name    : PositivityTheory.RgUd.T.Nil.Four.Phi2.tr_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:11:38.376294+00:00
-- url     : https://prove2.me/theorems/f4f8e634-355a-5cb4-a61a-9f343adbd4ea
-- title:
--   Phi2: tr conj
-- statement:
--   The Phi2 construction uses the tr conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/FourierTransforms/TraceNilpotentConeProjection.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/FourierTransforms/TraceNilpotentConeProjection.lean#L56-L58

import Definitions.hex_b9.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_EInjective
import Definitions.hex_83.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_ContinuousQZ
import Definitions.hex_ed.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_TraceNilpotentConeProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four PositivityTheory.RgUd.T.Nil.Four.Phi2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.T.Nil.Four.Phi2.tr_conj (A P g g' : Matrix (Fin n) (Fin n) k) : trace (A * (g * P * g')) = trace (g' * A * g * P) := by sorry
