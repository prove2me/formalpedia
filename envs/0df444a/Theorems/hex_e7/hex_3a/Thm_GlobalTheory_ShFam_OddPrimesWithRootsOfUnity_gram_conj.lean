-- Prove2me | Theorems.hex_e7.hex_3a.Thm_GlobalTheory_ShFam_OddPrimesWithRootsOfUnity_gram_conj
-- name    : GlobalTheory.ShFam.OddPrimesWithRootsOfUnity.gram_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T06:49:59.497128+00:00
-- url     : https://prove2.me/theorems/e73a18d4-f20c-51b4-9172-3d7c3f94a226
-- title:
--   Odd Primes With Roots Of Unity: gram conj
-- statement:
--   The Odd Primes With Roots Of Unity construction uses the gram conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ToroidalBoundaryMetricData.lean#L353-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ToroidalBoundaryMetricData.lean#L353-L357

import Mathlib
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_ce.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictPosOfExists
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_60.hex_19.Thm_GlobalTheory_OneSpace_gram_conj
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ShFam
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
variable {σ σ' : c.F →+* ℂ}
variable [SmoothOfRelativeDimension Dw.dim (genStr Z)]
open GlobalTheory.ShFam.OddPrimesWithRootsOfUnity
variable (x : OddPrimesWithRootsOfUnity Z)
variable {y : CxPts (genStr Z) σ}

theorem GlobalTheory.ShFam.OddPrimesWithRootsOfUnity.gram_conj {y' : CxPts (genStr Z) σ'} (e : y'.1 = spMap (starRingEnd ℂ) ≫ y.1)
    (f : EigFrame Z σ (y.1 ≫ genι Z)) (f' : EigFrame Z σ' (y'.1 ≫ genι Z)) (τ : E →+* ℂ)
    (h : ∀ i, f'.v τ i = spMap (dualMap (starRingEnd ℂ)) ≫ f.v τ i) :
    x.gram y' f' τ = (x.gram y f τ).map (starRingEnd ℂ) := by sorry
