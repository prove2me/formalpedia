-- Prove2me | Theorems.hex_f8.hex_2c.Thm_GlobalTheory_DivSecAtlas_isPotential_divPot_of_generic
-- name    : GlobalTheory.DivSecAtlas.isPotential_divPot_of_generic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:59:45.220555+00:00
-- url     : https://prove2.me/theorems/f82cc8ad-d83c-56cc-866d-94f72049bc1e
-- title:
--   Div Sec Atlas: is Potential div Pot of generic
-- statement:
--   The Div Sec Atlas construction uses the is Potential div Pot of generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundedSectionLogNorm.lean#L19-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundedSectionLogNorm.lean#L19-L69

import Mathlib
import Definitions.hex_39.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessRelFnB
import Definitions.hex_c3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPotentialPullback
import Definitions.hex_e4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothRatioOfLocalGeneratorsStatement
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgAtlasAtlasOf
import Definitions.hex_33.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexPointsNonemptyDenseVariety
import Definitions.hex_7c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedSectionLogNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DivSecAtlas
open scoped ContDiff

theorem GlobalTheory.DivSecAtlas.isPotential_divPot_of_generic {F : Type} [Field F] [NumberField F] {Y : Var F} {σ : F →+* ℂ} {m : ℕ}
    {C : Fin m → Closeds Y.X} {n : Fin m → Pts Y σ → ℝ} (hn : ∀ i, IsDivNorm (Y.an σ) (C i) (n i))
    (hgen : ∀ i, genericPoint Y.X ∉ C i) (B : FinHolAtlas Y.dim (Pts Y σ)) (hB : IsAlgAtlas B) :
    IsPotential B (GlobalTheory.DivSec.divPot hn) := by sorry
