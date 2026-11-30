-- Prove2me | Theorems.hex_e7.hex_5f.Thm_Formalism_H_poissonSchwartz_of
-- name    : Formalism.H.poissonSchwartz_of
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:22:46.53277+00:00
-- url     : https://prove2.me/theorems/e75ff038-249a-43c4-b921-8cd4acdd4549
-- title:
--   H: poisson Schwartz of
-- statement:
--   The H construction uses the poisson Schwartz of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeTheta/LatticeThetaProofs/Assembly.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeTheta/LatticeThetaProofs/Assembly.lean#L50-L53

import Definitions.hex_7a.hex_5c.Def_Formalism_LatticeTheta_LatticeSummableDecay
import Definitions.hex_0d.hex_d7.Def_Formalism_LatticeTheta_LatticeThetaProofs_Assembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Asymptotics Complex
open scoped FourierTransform RealInnerProductSpace SchwartzMap
noncomputable section
open Formalism Formalism.H
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem Formalism.H.poissonSchwartz_of (hP : PoissonDecay V) (h6 : SchwartzDecay V) : PoissonSchwartz V := by sorry
