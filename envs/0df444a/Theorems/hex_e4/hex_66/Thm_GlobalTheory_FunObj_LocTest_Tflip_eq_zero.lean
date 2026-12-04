-- Prove2me | Theorems.hex_e4.hex_66.Thm_GlobalTheory_FunObj_LocTest_Tflip_eq_zero
-- name    : GlobalTheory.FunObj.LocTest.Tflip_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:23:44.01225+00:00
-- url     : https://prove2.me/theorems/e466f08f-527f-516b-8fcc-86249327ecbb
-- title:
--   Loc Test: Tflip eq zero
-- statement:
--   The Loc Test construction uses the Tflip eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MoveArgsOneTranspose.lean#L85-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MoveArgsOneTranspose.lean#L85-L93

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_e8.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MoveArgsOneTranspose
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.LocTest
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}

theorem GlobalTheory.FunObj.LocTest.Tflip_eq_zero {G : GridData L sc} (W : G.Weil) (B : Frames G) (t : T) (Φ : G.Datum) (w : Pl D.host.E) {n : ℕ}
    (hn : D.R.m = n + 1) (x : (locGrid G t w).Args) (hx : x (.theta (n + 1) n) ∉ matLat _ (stdLat (Kw w) _)) :
    Tflip W B t Φ w x = 0 := by sorry
