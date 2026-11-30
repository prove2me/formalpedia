-- Prove2me | Theorems.hex_f3.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_chartIdeal_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.GrDeg.chartIdeal_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:04:58.120226+00:00
-- url     : https://prove2.me/theorems/f3e2af80-5356-4dae-b0df-d20c458805dc
-- title:
--   Gr Deg: chart Ideal eq
-- statement:
--   The Gr Deg construction uses the chart Ideal eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GraphIdealFibreChartDegree.lean#L199-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GraphIdealFibreChartDegree.lean#L199-L266

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealFibreChartDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
variable {P : Ideal (MRing ι)} {g : (Σ k, ι₂ k) → MRing ι}

theorem GlobalTheory.CompanionTheory.Ar.Giv.GrDeg.chartIdeal_eq (G : GenFibre inlV (graphIdeal P g))
    (hg : ∀ k₂, ∃ j, g ⟨k₂, j⟩ ∉ P) (hP : imageZ inlV (graphIdeal P g) = P)
    (i : ∀ k, fibreIdx (Sum.elim ι ι₂) (Sum.inl : K → K ⊕ K₂) k)
    (hi : IsChart (fibreIdeal Sum.inl G) i) :
    chartIdeal (fibreIdeal Sum.inl G) i =
      RingHom.ker (aeval (cpt G fun k => (av G ⟨k, i (fb k)⟩)⁻¹) :
        MvPolynomial (FV ι ι₂) G.Φ →ₐ[G.Φ] G.Φ) := by sorry
