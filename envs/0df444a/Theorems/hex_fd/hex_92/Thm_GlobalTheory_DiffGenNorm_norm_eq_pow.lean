-- Prove2me | Theorems.hex_fd.hex_92.Thm_GlobalTheory_DiffGenNorm_norm_eq_pow
-- name    : GlobalTheory.DiffGenNorm.norm_eq_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:04:34.261488+00:00
-- url     : https://prove2.me/theorems/fd92f93e-9172-5202-b771-37c30c28ca31
-- title:
--   Diff Gen Norm: norm eq pow
-- statement:
--   The Diff Gen Norm construction uses the norm eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentIdealPAdicNorm.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentIdealPAdicNorm.lean#L65-L75

import Mathlib
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicityDifferentEq
import Definitions.hex_4b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuation
import Definitions.hex_fb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentIdealPAdicNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
open IsDedekindDomain UniqueFactorizationMonoid
open GlobalTheory GlobalTheory.DiffGenNorm
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime] (φ : 𝓞 E →+* ↥(intO ℂ_[p]))

theorem GlobalTheory.DiffGenNorm.norm_eq_pow {π : 𝓞 E} (hπ : (primeOf φ).intValuation π = WithZero.exp (-1)) {x : 𝓞 E} (hx : x ≠ 0) {n : ℕ}
    (hn : (primeOf φ).intValuation x = WithZero.exp (-(n : ℤ))) :
    ‖((φ x : ↥(intO ℂ_[p])) : ℂ_[p])‖ = ‖((φ π : ↥(intO ℂ_[p])) : ℂ_[p])‖ ^ n := by sorry
