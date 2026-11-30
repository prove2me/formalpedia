-- Prove2me | Theorems.hex_fb.hex_df.Thm_PositivityTheory_RgUd_T_LocStepPf_continuous_pZ
-- name    : PositivityTheory.RgUd.T.LocStepPf.continuous_pZ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:41:56.011234+00:00
-- url     : https://prove2.me/theorems/fbdfb7b7-1660-5211-ba88-0f1c3cc806cc
-- title:
--   Loc Step Pf: continuous p Z
-- statement:
--   The Loc Step Pf construction uses the continuous p Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/LocalContinuity/LocalDescentHolds.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/LocalContinuity/LocalDescentHolds.lean#L15-L20

import Definitions.hex_4d.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_LocStep
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_2b.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_LocalContinuity_LocalDescentHolds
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
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.LocStepPf
open PositivityTheory.RgUd.T
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ}

theorem PositivityTheory.RgUd.T.LocStepPf.continuous_pZ (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) :
    Continuous (pZ Z : Matrix (Fin n) (Fin n) k → _) := by sorry
