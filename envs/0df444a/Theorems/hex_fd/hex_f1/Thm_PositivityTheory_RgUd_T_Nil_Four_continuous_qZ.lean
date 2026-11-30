-- Prove2me | Theorems.hex_fd.hex_f1.Thm_PositivityTheory_RgUd_T_Nil_Four_continuous_qZ
-- name    : PositivityTheory.RgUd.T.Nil.Four.continuous_qZ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:53:20.905174+00:00
-- url     : https://prove2.me/theorems/fdf1d609-9723-58cb-a036-29d410d67b2f
-- title:
--   Four: continuous q Z
-- statement:
--   The Four construction uses the continuous q Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/FourierTransforms/ContinuousQZ.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/FourierTransforms/ContinuousQZ.lean#L15-L18

import Definitions.hex_0d.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseP
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_83.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_ContinuousQZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ}

theorem PositivityTheory.RgUd.T.Nil.Four.continuous_qZ (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) :
    Continuous (qZ Z : Matrix (Fin n) (Fin n) k → _) := by sorry
