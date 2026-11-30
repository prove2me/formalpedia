-- Prove2me | Theorems.hex_f6.hex_6b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ModelDdcForms_rComp_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.rComp_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:01:41.886358+00:00
-- url     : https://prove2.me/theorems/f66bde6e-5b86-48ed-a44e-c66c760eadc4
-- title:
--   Model Ddc Forms: r Comp eq
-- statement:
--   The Model Ddc Forms construction uses the r Comp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ModelDdcForms.lean#L123-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ModelDdcForms.lean#L123-L126

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory

theorem GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.rComp_eq {X : Type} [TopologicalSpace X] {m : ℕ} (L : Fin m → LocPot X)
    (s : Fin m → X → X → ℂ) (i : Fin m) (y : X) :
    rComp L s i y = Real.exp 1 - 2 * logNormSec (L i) (s i) y := by sorry
