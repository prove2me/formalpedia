-- Prove2me | Theorems.hex_ef.hex_2f.Thm_UpperTheory_V_TR_continuous_expU
-- name    : UpperTheory.V.TR.continuous_expU
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:18:53.750047+00:00
-- url     : https://prove2.me/theorems/ef2f3e0f-13f3-509c-831b-f40e6d23391e
-- title:
--   TR: continuous exp U
-- statement:
--   The TR construction uses the continuous exp U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RChar2.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RChar2.lean#L49-L51

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_c7.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RChar2
import Theorems.hex_fd.hex_42.Thm_GlobalTheory_CuspRep_continuous_expU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Topology
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TR
variable {ι : Type} [Fintype ι]
omit [Fintype ι]

theorem UpperTheory.V.TR.continuous_expU : Continuous (expU : (ι → ℝ) → (ι → ℝ)ˣ) := by sorry
