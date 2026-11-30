-- Prove2me | Theorems.hex_fe.hex_24.Thm_GlobalTheory_AmpleSpan_ker_sup_span_eq_top
-- name    : GlobalTheory.AmpleSpan.ker_sup_span_eq_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:19:37.341831+00:00
-- url     : https://prove2.me/theorems/fe249db2-f24f-4516-9e42-178183e80dc5
-- title:
--   Ample Span: ker sup span eq top
-- statement:
--   The Ample Span construction uses the ker sup span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L162-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L162-L253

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

theorem GlobalTheory.AmpleSpan.ker_sup_span_eq_top (f : X ⟶ Y) [IsAffine Y] [UniversallyClosed f] {H : LB X} {ι κ : Type}
    [Fintype ι] (t : ι → LB.Sec H) (s : κ → LB.Sec H) (hcov : ⨆ j, nonzeroLocus (s j) = ⊤)
    (c : κ → ι → Γ(Y, ⊤))
    (hc : ∀ j k, (s j).f k = ∑ l, (f.appLE ⊤ (H.U k) le_top).hom (c j l) * (t l).f k)
    (t₀ : LB.Sec H) (hD : IsCompact (nonzeroLocus t₀ : Set X)) (r : ι → Γ(X, nonzeroLocus t₀))
    (hr : ∀ l, IsRatio (t l) t₀ (r l)) :
    RingHom.ker (MvPolynomial.eval₂Hom (f.appLE ⊤ (nonzeroLocus t₀) le_top).hom r) ⊔
      Ideal.span (Set.range fun j => ∑ l, MvPolynomial.C (c j l) * MvPolynomial.X l) = ⊤ := by sorry
