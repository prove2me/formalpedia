-- Prove2me | Theorems.hex_f0.hex_9f.Thm_GlobalTheory_isPotentialOn_contDiffAt_top_compatChart
-- name    : GlobalTheory.isPotentialOn_contDiffAt_top_compatChart
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:28:57.839114+00:00
-- url     : https://prove2.me/theorems/f09faeb2-8449-4f73-908f-3d3e5aa9fcc3
-- title:
--   Global Theory: is Potential On cont Diff At top compat Chart
-- statement:
--   The Global Theory construction uses the is Potential On cont Diff At top compat Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialSmoothOnOpen.lean#L9-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialSmoothOnOpen.lean#L9-L31

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_5d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOnOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
open GlobalTheory

theorem GlobalTheory.isPotentialOn_contDiffAt_top_compatChart {e : ℕ} {X : Type} [TopologicalSpace X]
    (A : FinHolAtlas e X) (P : LocPot X) (O : Set X)
    (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (z : Fin e → ℂ) (hO : IsOpen O)
    (hP : IsPotentialOn A O P) (hψ : IsCompatChart A ψ)
    (hz : z ∈ ψ.target) (hzO : ψ.symm z ∈ O) :
    ContDiffAt ℝ ∞ (P.φ (ψ.symm z) ∘ ψ.symm) z := by sorry
