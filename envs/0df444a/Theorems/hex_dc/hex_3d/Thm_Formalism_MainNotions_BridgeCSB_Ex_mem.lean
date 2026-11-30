-- Prove2me | Theorems.hex_dc.hex_3d.Thm_Formalism_MainNotions_BridgeCSB_Ex_mem
-- name    : Formalism.MainNotions.BridgeCSB.Ex_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:52:58.193631+00:00
-- url     : https://prove2.me/theorems/dc3d2899-71d7-546b-8c0e-a2d85719617e
-- title:
--   Bridge CSB: Ex mem
-- statement:
--   The Bridge CSB construction uses the Ex mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L999-L999
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L999-L999

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open MeasureTheory Matrix
open scoped ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}

theorem Formalism.MainNotions.BridgeCSB.Ex_mem (x : Ix k r → ℝ) : Matrix.of (Ex x) ∈ Nset k r := by sorry
