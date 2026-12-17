-- Prove2me | Theorems.hex_f3.hex_a6.Thm_GlobalTheory_ConstLat_EigenMinor_sum_lt_of_nonarch
-- name    : GlobalTheory.ConstLat.EigenMinor.sum_lt_of_nonarch
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:20:18.067408+00:00
-- url     : https://prove2.me/theorems/f3a611e7-a620-5d79-b489-b44cd8d41720
-- title:
--   Eigen Minor: sum lt of nonarch
-- statement:
--   The Eigen Minor construction uses the sum lt of nonarch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalizationNearDistinctEigenvalues.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalizationNearDistinctEigenvalues.lean#L52-L59

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_af.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequalityStatement
import Definitions.hex_00.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalizationNearDistinctEigenvalues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.EigenMinor
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ)
variable {w}

theorem GlobalTheory.ConstLat.EigenMinor.sum_lt_of_nonarch (hw : IsNonarchimedean w) {α : Type} (s : Finset α) (a : α → K) {c : ℝ} (hc : 0 < c)
    (h : ∀ σ ∈ s, w (a σ) < c) : w (∑ σ ∈ s, a σ) < c := by sorry
