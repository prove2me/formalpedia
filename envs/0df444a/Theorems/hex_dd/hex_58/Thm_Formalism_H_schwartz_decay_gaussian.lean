-- Prove2me | Theorems.hex_dd.hex_58.Thm_Formalism_H_schwartz_decay_gaussian
-- name    : Formalism.H.schwartz_decay_gaussian
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:53:35.986798+00:00
-- url     : https://prove2.me/theorems/dd587508-ca81-43a1-97d4-c71b2f4020ff
-- title:
--   H: schwartz decay gaussian
-- statement:
--   The H construction uses the schwartz decay gaussian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeTheta/LatticeThetaProofs/GaussSchwartz.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeTheta/LatticeThetaProofs/GaussSchwartz.lean#L62-L66

import Definitions.hex_7a.hex_5c.Def_Formalism_LatticeTheta_LatticeSummableDecay
import Definitions.hex_ef.hex_0f.Def_Formalism_LatticeTheta_LatticeThetaProofs_GaussSchwartz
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
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem Formalism.H.schwartz_decay_gaussian : SchwartzDecay V := by sorry
