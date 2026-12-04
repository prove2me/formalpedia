-- Prove2me | Theorems.hex_fa.hex_b0.Thm_P2M_GlobalTheory_Tow_IsCompFn_map__f3839b3bdf8a
-- name    : P2M_GlobalTheory_Tow_IsCompFn_map__f3839b3bdf8a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:19:37.266105+00:00
-- url     : https://prove2.me/theorems/fab03e34-f544-5e8c-bc75-e6c2b33b77da
-- title:
--   P2 M Global Theory Tow Is Comp Fn map  f3839b3bdf8a: P2 M Global Theory Tow Is Comp Fn map  f3839b3bdf8a
-- statement:
--   The P2 M Global Theory Tow Is Comp Fn map  f3839b3bdf8a construction uses the P2 M Global Theory Tow Is Comp Fn map  f3839b3bdf8a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsLevDatHalfLatInd.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsLevDatHalfLatInd.lean#L97-L100

import Mathlib
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CompIntField
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsLevDatHalfLatInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.NX
open scoped TensorProduct
open Classical
open GlobalTheory GlobalTheory.Tow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_GlobalTheory_Tow_IsCompFn_map__f3839b3bdf8a {E : ExpSet D} {N : ℕ} {c c' : GA D E.W → ℂ} (h : IsCompFn E N c) (h' : IsCompFn E N c')
    (f : ℂ → ℂ → ℂ) : IsCompFn E N fun g => f (c g) (c' g) := by sorry

alias «GlobalTheory».«Tow».«IsCompFn».«map₂» := P2M_GlobalTheory_Tow_IsCompFn_map__f3839b3bdf8a
