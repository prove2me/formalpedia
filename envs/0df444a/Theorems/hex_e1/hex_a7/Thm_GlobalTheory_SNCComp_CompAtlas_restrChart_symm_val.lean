-- Prove2me | Theorems.hex_e1.hex_a7.Thm_GlobalTheory_SNCComp_CompAtlas_restrChart_symm_val
-- name    : GlobalTheory.SNCComp.CompAtlas.restrChart_symm_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:02:08.559605+00:00
-- url     : https://prove2.me/theorems/e1a79724-820f-52a3-bcf5-d51f7b74fc7a
-- title:
--   Comp Atlas: restr Chart symm val
-- statement:
--   The Comp Atlas construction uses the restr Chart symm val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncComponentHolomorphicAtlas.lean#L116-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncComponentHolomorphicAtlas.lean#L116-L122

import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_97.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentHolomorphicAtlas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.SNCComp
open scoped ENNReal
open GlobalTheory GlobalTheory.SNCComp GlobalTheory.SNCComp.CompAtlas
open Set Topology Filter
noncomputable section
open scoped Classical
variable {Y : Type} [TopologicalSpace Y] {n : ℕ}

theorem GlobalTheory.SNCComp.CompAtlas.restrChart_symm_val (χ : OpenPartialHomeomorph Y (Fin (n + 1) → ℂ)) (a : Fin (n + 1))
    (S : Set Y) (hS : ∀ w ∈ χ.source, w ∈ S ↔ χ w a = 0) (y₀ : S) {z : Fin n → ℂ}
    (hz : z ∈ (restrChart χ a S hS y₀).target) :
    ((restrChart χ a S hS y₀).symm z).1 = χ.symm (ins a z) := by sorry
