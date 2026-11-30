-- Prove2me | Theorems.hex_f7.hex_21.Thm_GlobalTheory_AmpleSpan_embedsBy_baseAt
-- name    : GlobalTheory.AmpleSpan.embedsBy_baseAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:43:44.58981+00:00
-- url     : https://prove2.me/theorems/f7214e04-616b-47ba-af12-444bff380f92
-- title:
--   Ample Span: embeds By base At
-- statement:
--   The Ample Span construction uses the embeds By base At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L652-L660
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L652-L660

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
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] {L : LB A.left} {N : ℕ}

theorem GlobalTheory.AmpleSpan.embedsBy_baseAt [UniversallyClosed A.hom] (hL : L.IsLB) (hA : VeryAmpleAt A L N)
    {V : S.Opens} (hV : IsAffineOpen V) {R : Type} [CommRing R]
    (x : Spec (CommRingCat.of R) ⟶ (overRes (T := baseOver S) V).left) {ι : Type} [Fintype ι]
    (t : ι → LB.Sec (LPow A L N (baseAt x)))
    (ht : Submodule.span Γ((baseAt x).left, ⊤)
      (Set.range fun i => (SecM.ofSec A (t i) : SecM A L N (baseAt x))) = ⊤) :
    EmbedsBy (fst (baseAt x) A).left t := by sorry
