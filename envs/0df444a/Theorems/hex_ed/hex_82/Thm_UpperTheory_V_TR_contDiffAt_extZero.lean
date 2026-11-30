-- Prove2me | Theorems.hex_ed.hex_82.Thm_UpperTheory_V_TR_contDiffAt_extZero
-- name    : UpperTheory.V.TR.contDiffAt_extZero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:11:12.245144+00:00
-- url     : https://prove2.me/theorems/ed82d9ec-f054-5459-85a1-88ee71fd3dce
-- title:
--   TR: cont Diff At ext Zero
-- statement:
--   The TR construction uses the cont Diff At ext Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RChar2.lean#L92-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RChar2.lean#L92-L97

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_c7.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RChar2
import Theorems.hex_7c.hex_b7.Thm_GlobalTheory_CuspRep_contDiffAt_extZero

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

theorem UpperTheory.V.TR.contDiffAt_extZero (ψ : (ι → ℝ)ˣ →* ℂˣ) (hψ : Continuous ψ) (u : (ι → ℝ)ˣ) :
    ContDiffAt ℝ ∞ (extZero ψ) u := by sorry
