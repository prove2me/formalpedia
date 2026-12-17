-- Prove2me | Theorems.hex_dd.hex_f6.Thm_GlobalTheory_HodgeLocal_levi_sum_eq_zero
-- name    : GlobalTheory.HodgeLocal.levi_sum_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:35:23.293718+00:00
-- url     : https://prove2.me/theorems/ddf6c3b5-5fed-5a4b-ad3d-e4ad554345db
-- title:
--   Hodge Local: levi sum eq zero
-- statement:
--   The Hodge Local construction uses the levi sum eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorGeneratorDominantRoot.lean#L76-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorGeneratorDominantRoot.lean#L76-L91

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_07.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureAllFormula
import Definitions.hex_e1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExponentsGeneratingDivisorAtPointStatement
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorGeneratorDominantRoot
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.AnForm.M GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam
open Filter Topology
open GlobalTheory GlobalTheory.HodgeLocal

theorem GlobalTheory.HodgeLocal.levi_sum_eq_zero {n : ℕ} {κ : Type} (s : Finset κ) (c : κ → ℝ) (φ : κ → (Fin n → ℂ) → ℝ)
    {y : Fin n → ℂ} (h : ∀ i, ContDiffAt ℝ 2 (φ i) y ∧ ∀ w, ReciprocityTheory.AnForm.levi (φ i) y w = 0) :
    ContDiffAt ℝ 2 (fun v => ∑ i ∈ s, c i * φ i v) y ∧
      ∀ w, ReciprocityTheory.AnForm.levi (fun v => ∑ i ∈ s, c i * φ i v) y w = 0 := by sorry
