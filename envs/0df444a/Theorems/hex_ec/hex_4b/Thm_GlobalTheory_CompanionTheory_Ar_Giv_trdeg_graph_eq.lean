-- Prove2me | Theorems.hex_ec.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_trdeg_graph_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.trdeg_graph_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:02:46.459303+00:00
-- url     : https://prove2.me/theorems/ec4bb266-1e78-4134-b04c-6000bfa2c1e9
-- title:
--   Giv: trdeg graph eq
-- statement:
--   The Giv construction uses the trdeg graph eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GraphIdealArithmeticVarietyImage.lean#L397-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GraphIdealArithmeticVarietyImage.lean#L397-L408

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_ce.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreDimB
import Definitions.hex_d9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealArithmeticVarietyImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]

theorem GlobalTheory.CompanionTheory.Ar.Giv.trdeg_graph_eq (P : Ideal (MRing ι)) [P.IsPrime] (g : (Σ k, ι₂ k) → MRing ι)
    (L : Type) [Field L] [Algebra (MvPolynomial K₂ (MRing ι ⧸ P)) L]
    [IsFractionRing (MvPolynomial K₂ (MRing ι ⧸ P)) L] (hne : ∀ k₂, ∃ j, g ⟨k₂, j⟩ ∉ P)
    (hB : Function.Injective (algebraMap ℤ (MvPolynomial K₂ (MRing ι ⧸ P)))) :
    Algebra.trdeg ℤ (MRing (Sum.elim ι ι₂) ⧸ graphIdeal P g) =
      @Algebra.trdeg ℤ (MvPolynomial K₂ (MRing ι ⧸ P)) _ _ (Ring.toIntAlgebra _) := by sorry
