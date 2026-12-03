-- Prove2me | Theorems.hex_ff.hex_8f.Thm_Formalism_L2_GlobalTheoryTheory_theta_power_of_first_layer
-- name    : Formalism.L2.GlobalTheoryTheory.theta_power_of_first_layer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:13:50.423282+00:00
-- url     : https://prove2.me/theorems/ff8f3c55-5611-5cf4-b64a-f28f5dc28657
-- title:
--   Global Theory Theory: theta power of first layer
-- statement:
--   The Global Theory Theory construction uses the theta power of first layer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NormSqLatticeFunctionEq.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NormSqLatticeFunctionEq.lean#L34-L37

import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions NumberField

theorem Formalism.L2.GlobalTheoryTheory.theta_power_of_first_layer {D : D7} {δ : ℂ} {e : TaylorLogMetric.FamE D} (h : GL3Theta.thPow D D.host.ccK δ e) : ThPow D δ e := by sorry
