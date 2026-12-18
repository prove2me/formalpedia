-- Prove2me | Theorems.hex_fa.hex_a9.Thm_UpperTheory_Lit_Bur_factor_gap
-- name    : UpperTheory.Lit.Bur.factor_gap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:31:55.474316+00:00
-- url     : https://prove2.me/theorems/faa96d2d-8054-57f2-9ee3-75ec1383499d
-- title:
--   Bur: factor gap
-- statement:
--   The Bur construction uses the factor gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SepGap.lean#L205-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SepGap.lean#L205-L220

import Mathlib
import Definitions.hex_34.hex_29.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_BurGapOfHyp
import Definitions.hex_7d.hex_bc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_GapArith
import Definitions.hex_3d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeparationLineOfBessel
import Definitions.hex_41.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsBesselFrameOfBesselDatumRealPlaceStatement
import Definitions.hex_39.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardCharTraceSingleRealPlaceStatement
import Definitions.hex_92.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselCharacterRealPlaceUnipotentEqTraceStatement
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopLineFromSeparation
import Definitions.hex_3b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactorisationFromTopLine
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_38.hex_16.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SepGap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur

theorem UpperTheory.Lit.Bur.factor_gap (hB : BurGapPos) (hCT : CoefTensor) (hTS : TopSep) (hT : RowTower) (D : D7) (large₂ : SizeData₂ D)
    (hsz : SizeRows large₂) (q : OffQ D) (s : GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.Sizes D) (T : Type) (L : LevCh D T) (μ0 : T) (hμ : L.Is μ0)
    (sc : Consts) (hc : sc.cGap = 1) (G : GridData L sc) (W : G.Weil) (M : Vol G) (hM : M.IsRow)
    (M₀ : DSModel (Yc D 0) (parB (Ptw D) 0)) (h₀ : cart M₀ = W.cart (.grid 0 0)) (w : SmT M₀) :
    ∃ a : G.RealVec → Module.Dual ℂ (coefPlus G W.θ).W → ℂ, ∀ t ∈ Rows L W.θ M₀, ∀ Ψ ∈ Cols G W.θ, ∀ Φ,
      ∃ l : ℂ, ∀ ρ ξ, fPsiPhi W M ρ ξ Ψ Φ (t w) = a ρ ξ * l := by sorry
