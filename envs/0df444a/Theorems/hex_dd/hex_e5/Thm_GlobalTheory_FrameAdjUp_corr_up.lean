-- Prove2me | Theorems.hex_dd.hex_e5.Thm_GlobalTheory_FrameAdjUp_corr_up
-- name    : GlobalTheory.FrameAdjUp.corr_up
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:32:25.023238+00:00
-- url     : https://prove2.me/theorems/dde54535-f512-5581-a442-045adea2f375
-- title:
--   Frame Adj Up: corr up
-- statement:
--   The Frame Adj Up construction uses the corr up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/FrameAdjointnessSeriesOfPullback.lean#L116-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/FrameAdjointnessSeriesOfPullback.lean#L116-L141

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_9b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSymmetryIffPullback
import Definitions.hex_f9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameAdjointnessSeriesOfPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
noncomputable section
open GlobalTheory GlobalTheory.FrameAdjUp
variable {X X' Y P P' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K K₁ W : Type} [Fintype K] [Fintype K₁]
  [Fintype W]

theorem GlobalTheory.FrameAdjUp.corr_up (hL : L.IsLB) (hL' : L'.IsLB) (w : LB.Iso L' (L.pull F)) (φ' : K → (Y ⟶ X')) (ε : K → ℤ)
    (a : LB.Gen (LB.LinComb L' φ' ε)) (c : LB.Gen (LB.LinComb L (fun k => φ' k ≫ F) ε))
    (hm : LB.Gen.Maps (LB.linCombIso w φ' ε) a (flatGen L F φ' ε c))
    (φ : K₁ → (Y ⟶ X)) (ε₁ : K₁ → ℤ) (e : LB.Gen (LB.LinComb L φ ε₁)) (hc : LB.Gen.Corr L _ _ _ _ c e)
    (ψ' : W → (P' ⟶ X')) (ψ : W → (P ⟶ X)) (δ : W → ℤ) (v' : LB.Gen (LB.LinComb L' ψ' δ))
    (v : LB.Gen (LB.LinComb L ψ δ)) (l' : Y ⟶ P') (l : Y ⟶ P)
    (hv : ∀ (y : Y) J J', Good L y J → Good L' y J' → val v l y J =
      (∏ k, gw w (l' ≫ ψ' k) y (J ((l' ≫ ψ' k) ≫ F)) (J' (l' ≫ ψ' k)) ^ δ k) * val v' l' y J')
    (s₁ s₂ : Y ⟶ Y)
    (hs : FormEq (Sum.elim (fun k => l' ≫ ψ' k) (fun k => s₁ ≫ φ' k)) (Sum.elim δ ε) (fun k => s₂ ≫ φ' k) ε)
    (u : Γ(Y, ⊤)ˣ)
    (h : LB.Gen.Corr L' _ _ _ _ (LB.mulGen L' _ _ _ _ (LB.pullGen L' ψ' δ v' l') (LB.pullGen L' φ' ε a s₁))
      (FrameSym.scale _ _ u (LB.pullGen L' φ' ε a s₂))) :
    LB.Gen.Corr L _ _ _ _ (LB.mulGen L _ _ _ _ (LB.pullGen L ψ δ v l) (LB.pullGen L φ ε₁ e s₁))
      (FrameSym.scale _ _ u (LB.pullGen L φ ε₁ e s₂)) := by sorry
