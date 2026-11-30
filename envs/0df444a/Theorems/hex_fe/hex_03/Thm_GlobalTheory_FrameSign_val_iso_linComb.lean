-- Prove2me | Theorems.hex_fe.hex_03.Thm_GlobalTheory_FrameSign_val_iso_linComb
-- name    : GlobalTheory.FrameSign.val_iso_linComb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:36:00.16678+00:00
-- url     : https://prove2.me/theorems/fe03842d-1548-5890-8fa7-4285e0aa6711
-- title:
--   Frame Sign: val iso lin Comb
-- statement:
--   The Frame Sign construction uses the val iso lin Comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/AhFrameFactorEqNegOnePowRiemannForm.lean#L149-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/AhFrameFactorEqNegOnePowRiemannForm.lean#L149-L163

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_78.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TripleProductTorusPeriodicBounded
import Definitions.hex_62.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AhFrameFactorEqNegOnePowRiemannForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameSign
open GlobalTheory.AppellHumbertTrivial GlobalTheory.FrameUnits GlobalTheory.CubeValues

theorem GlobalTheory.FrameSign.val_iso_linComb {X : Scheme.{0}} (x : Sp ℂ ⟶ X) (L : LB X) {K : Type} [Fintype K] (φ : K → (X ⟶ X))
    (ε : K → ℤ) (w : LB.Iso L (L.LinComb φ ε)) (hw : w.IsGen) (J J' : K → L.ι) (j j' : L.ι)
    (hJ : ⊤ ≤ x ⁻¹ᵁ L.wchart φ J) (hJ' : ⊤ ≤ x ⁻¹ᵁ L.wchart φ J') (hj : ⊤ ≤ x ⁻¹ᵁ L.U j)
    (hj' : ⊤ ≤ x ⁻¹ᵁ L.U j') :
    valAt' x _ (w.s (J, j)).val =
      (valAt' x (L.U j ⊓ L.U j') (L.g j j').val ^ (-1 : ℤ) *
        ∏ k, valAt' (x ≫ φ k) (L.U (J k) ⊓ L.U (J' k)) (L.g (J k) (J' k)).val ^ ε k) *
        valAt' x _ (w.s (J', j')).val := by sorry
