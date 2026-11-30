-- Prove2me | Theorems.hex_fc.hex_74.Thm_GlobalTheory_AmpleSpan_EmbedsBy_secScal
-- name    : GlobalTheory.AmpleSpan.EmbedsBy.secScal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:18:43.829229+00:00
-- url     : https://prove2.me/theorems/fc741d43-d013-482d-bf10-e451233a7789
-- title:
--   Embeds By: sec Scal
-- statement:
--   The Embeds By construction uses the sec Scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L528-L539
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L528-L539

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
variable {L : LB X} {K K' : Type} [Fintype K] [Fintype K'] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
  {φ' : K' → (Y' ⟶ X)} {ε' : K' → ℤ} {h : Y' ⟶ Y}

theorem GlobalTheory.AmpleSpan.EmbedsBy.secScal (hL : L.IsLB) {B B' : Scheme.{0}} [IsAffine B] [IsAffine B'] {f : Y ⟶ B}
    {f' : Y' ⟶ B'} {g : B' ⟶ B} (sq : IsPullback h f' f g) {ι : Type}
    {s : ι → LB.Sec (LB.LinComb L φ ε)} (hs : EmbedsBy f s) {s' : ι → LB.Sec (LB.LinComb L φ' ε')}
    (hs' : ∀ i, GeneratorPullback.SecScal L φ' ε' (s' i) φ ε (s i) h 1) : EmbedsBy f' s' := by sorry
