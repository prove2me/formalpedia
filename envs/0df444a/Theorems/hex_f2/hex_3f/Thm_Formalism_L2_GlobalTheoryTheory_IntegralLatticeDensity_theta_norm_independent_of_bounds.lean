-- Prove2me | Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.theta_norm_independent_of_bounds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:06:03.485144+00:00
-- url     : https://prove2.me/theorems/f23fa939-8388-4f6c-9cbd-f86e1cfe5fc4
-- title:
--   Integral Lattice Density: theta norm independent of bounds
-- statement:
--   The Integral Lattice Density construction uses the theta norm independent of bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/Statement.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/Statement.lean#L79-L80

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Classical

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.theta_norm_independent_of_bounds (D : D7) (T : Tor D) (C : ℝ) (e : FamE D) (h : th22 D T C e) :
    ThetaNormIndependent D T e := by sorry
