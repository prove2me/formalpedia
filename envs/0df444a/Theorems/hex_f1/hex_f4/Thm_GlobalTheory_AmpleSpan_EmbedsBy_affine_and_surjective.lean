-- Prove2me | Theorems.hex_f1.hex_f4.Thm_GlobalTheory_AmpleSpan_EmbedsBy_affine_and_surjective
-- name    : GlobalTheory.AmpleSpan.EmbedsBy.affine_and_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:19:44.227427+00:00
-- url     : https://prove2.me/theorems/f1f4b374-6666-48e3-9516-7b7dd278b0b0
-- title:
--   Embeds By: affine and surjective
-- statement:
--   The Embeds By construction uses the affine and surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L266-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L266-L379

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}

theorem GlobalTheory.AmpleSpan.EmbedsBy.affine_and_surjective {f : X ⟶ Y} [IsAffine Y] [UniversallyClosed f] {H : LB X}
    {ι κ : Type} [Fintype ι] [Finite κ] {s : κ → LB.Sec H} (hs : EmbedsBy f s) {t : ι → LB.Sec H}
    (hst : ∀ j, InSpan f t (s j)) (t₀ : LB.Sec H) :
    IsAffineOpen (nonzeroLocus t₀) ∧ ∀ r : ι → Γ(X, nonzeroLocus t₀),
      (∀ l, IsRatio (t l) t₀ (r l)) → Function.Surjective
        (MvPolynomial.eval₂Hom (f.appLE ⊤ (nonzeroLocus t₀) le_top).hom r) := by sorry
