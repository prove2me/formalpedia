-- Prove2me | Theorems.hex_e6.hex_86.Thm_GlobalTheory_FinPl_ShapeSecond_ae_charUnramAt
-- name    : GlobalTheory.FinPl.ShapeSecond.ae_charUnramAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T04:07:54.609023+00:00
-- url     : https://prove2.me/theorems/e686fedd-584b-5a5b-8a26-4954e13e1359
-- title:
--   Shape Second: ae char Unram At
-- statement:
--   The Shape Second construction uses the ae char Unram At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AeCharUnramAt.lean#L14-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AeCharUnramAt.lean#L14-L35

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_0b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PZeroHyperbolicZeroEqOne
import Definitions.hex_57.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AeCharUnramAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.ShapeSecond
variable {D : D7}
set_option maxHeartbeats 2000000

theorem GlobalTheory.FinPl.ShapeSecond.ae_charUnramAt (χ : (AE D)ˣ →* Circle) (hχ : Continuous χ) :
    ∀ᶠ v : GlobalTheory.FinPl.Pl D in Filter.cofinite, GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.CharUnramAt D χ v := by sorry
