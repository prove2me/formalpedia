-- Prove2me | Theorems.hex_ff.hex_c7.Thm_Formalism_MainNotions_GL3Theta_G1_ePhI_fin
-- name    : Formalism.MainNotions.GL3Theta.G1.ePhI_fin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:57:56.60301+00:00
-- url     : https://prove2.me/theorems/ffc71ae5-91a7-5b51-ba1c-3f7fa3d3e6ad
-- title:
--   G1: e Ph I fin
-- statement:
--   The G1 construction uses the e Ph I fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Theta.lean#L284-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Theta.lean#L284-L285

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Theta
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric

theorem Formalism.MainNotions.GL3Theta.G1.ePhI_fin {p : ℕ} [Fact p.Prime] (g : G1 p) (r : ℕ) :
    g.ePhI (Fin r) = ePh g.lam g.abelian₂ g.C g.wq r := by sorry
