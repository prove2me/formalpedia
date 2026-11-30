-- Prove2me | Theorems.hex_f6.hex_26.Thm_GlobalTheory_LeviChern_ddcAt_rComp_eq_formAt
-- name    : GlobalTheory.LeviChern.ddcAt_rComp_eq_formAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:46:01.072834+00:00
-- url     : https://prove2.me/theorems/f62632b2-744d-4b28-8c05-07ff7c4ab034
-- title:
--   Levi Chern: ddc At r Comp eq form At
-- statement:
--   The Levi Chern construction uses the ddc At r Comp eq form At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcBoundaryPotentialEqForm.lean#L22-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcBoundaryPotentialEqForm.lean#L22-L106

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_e3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothInChart
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_56.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcBoundaryPotentialEqForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.LeviChern
open Filter Topology

theorem GlobalTheory.LeviChern.ddcAt_rComp_eq_formAt : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X),
    IsBoundary A L s D → ∀ (i : Fin m) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)),
    IsCompatChart A ψ → ∀ z ∈ ψ.target, ψ.symm z ∉ D i → ∀ w,
    ddcAt ψ (rComp L s i) z w = formAt ψ (L i) z w := by sorry
