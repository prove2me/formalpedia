-- Prove2me | Theorems.hex_e0.hex_75.Thm_GlobalTheory_ArcOrder_order_of_arcWit
-- name    : GlobalTheory.ArcOrder.order_of_arcWit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T10:58:52.011099+00:00
-- url     : https://prove2.me/theorems/e0752f1a-042e-5c52-9deb-bda60819adad
-- title:
--   Arc Order: order of arc Wit
-- statement:
--   The Arc Order construction uses the order of arc Wit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullbackModelArcPeriod.lean#L128-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullbackModelArcPeriod.lean#L128-L151

import Mathlib
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntOfIsIntegral
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_2b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrameOfFreeSec
import Definitions.hex_cb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHolds
import Definitions.hex_24.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDataPsiValuationEqHalfForm
import Definitions.hex_b3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcGenericPointDescendsToPowerSeries
import Definitions.hex_a9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AdmissibleBasePowerSeriesSpanX
import Definitions.hex_95.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SemiAbelianModelDeterminedByGenericFibre
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_5f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcPeriod
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.ArcOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l}

theorem GlobalTheory.ArcOrder.order_of_arcWit {O O₂ : Type} [CommRing O] [CommRing O₂] {β : O →+* c.F} {β₂ : O₂ →+* c.F}
    (Z : Model Xo c β) (Y : Model Xo c β₂) (BD : EffCartierData Z.X) (φ : InvFun (𝓞 E))
    (hφ : ∀ (n : ℕ) (k : ℕ) (B : (Fin n → 𝓞 E) → (Fin n → 𝓞 E) → ℝ), φ.toFun n (fun a b => k * B a b) = k * φ.toFun n B)
    (hpol : IsPhiDiv φ Z BD) {O' : Type} [CommRing O'] [IsDomain O'] {b : O₂ →+* O'} {a : ArcIn D l β₂ O' b}
    [Module.Finite (𝓞 E) a.D₀.X] {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] (hV : CDvr V) {f : O' →+* V} {u : V}
    {χ' : Sp V ⟶ Y.X} (hfi : Function.Injective f) (A : ArcWit Y a (maximalIdeal V) f u χ')
    (y : Sp (FractionRing V) ⟶ Xo.XF c) (χ : Sp V ⟶ Z.X) (hZ : jK V ≫ χ = y ≫ Z.j) (hY : jK V ≫ χ' = y ≫ Y.j)
    {ϖ : V} (hϖ : Irreducible ϖ) (v : Vˣ) (k : ℕ) (hu : u = v * ϖ ^ k) :
    ∃ n : ℕ, (n : ℝ) = k * φ.eval a.D₀.X (fun p q => (a.be p q : ℝ)) ∧
      idlAlong BD.idealSheaf χ = Ideal.span {ϖ ^ n} := by sorry
