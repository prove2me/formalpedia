-- Prove2me | Theorems.hex_e3.hex_23.Thm_GlobalTheory_CompHS_Resol_adjEquiv_mul
-- name    : GlobalTheory.CompHS.Resol.adjEquiv_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:05:19.8568+00:00
-- url     : https://prove2.me/theorems/e323f23c-b3f3-5144-bc78-ed1d4faf08a0
-- title:
--   Resol: adj Equiv mul
-- statement:
--   The Resol construction uses the adj Equiv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsResolProjSpace.lean#L258-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsResolProjSpace.lean#L258-L285

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_42.hex_24.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsoOverOfIsOpenImmersion
import Definitions.hex_fb.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsResolProjSpace
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_1f.hex_5b.Thm_GlobalTheory_CompHS_Cartier_isLB_moving
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.HermTools GlobalTheory.ChowHt
open GlobalTheory.Adelic GlobalTheory.HilbertSamuel
open scoped Matrix ComplexOrder
variable {F : Type} [Field F] [NumberField F]
variable {Y : Scheme.{0}} {p : Y ⟶ Sp F} {Λ : Type} [AddCommGroup Λ] {B : Λ → LB Y}
open GlobalTheory.CompHS.Resol
variable {C : Common B} {U : Y.Opens} {D : ℕ} {a₁ a₂ : Λ} {W₁ : Submodule F (H0 p (B a₁) ⊤)}
  {W₂ : Submodule F (H0 p (B a₂) ⊤)} (R : Resol C U D W₁ W₂)
variable {κ : Λ} (ω : H0 R.str (LB.div R.K.bundle (R.pb κ)) R.off)

theorem GlobalTheory.CompHS.Resol.adjEquiv_mul (hω : NowhereZero ω) (h₁ : NoBase (C.isLB a₁) W₁ U) (j : ℕ) {s s' : Λ}
    (h : κ + (a₂ + D • a₁ + j • a₁) = s) (h' : κ + (a₂ + D • a₁ + (j + 1) • a₁) = s') (hs : a₁ + s = s') (w : W₁)
    (m : H0 R.str (R.pb s) R.off) :
    R.adjEquiv ω hω h₁ (j + 1) h' ((R.com.addChart hs).mul (restr le_top (H0.pull R.σ le_top w.1)) m) =
      (oneChart (isLB_tens R.K.isLB (R.com.isLB _)) R.Δ₁.isLB_moving (Nat.cast_succ j).symm).mul
        (restr le_top (R.Δ₁.lift w)) (R.adjEquiv ω hω h₁ j h m) := by sorry
