-- Prove2me | Theorems.hex_de.hex_e3.Thm_GlobalTheory_TanSec_Glue_appLE_dualApp_sec
-- name    : GlobalTheory.TanSec.Glue.appLE_dualApp_sec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:18:40.390785+00:00
-- url     : https://prove2.me/theorems/dee39077-4204-59e5-8c23-006f0a6f6e61
-- title:
--   Glue: app LE dual App sec
-- statement:
--   The Glue construction uses the app LE dual App sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentFrameAtFieldPoint.lean#L204-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentFrameAtFieldPoint.lean#L204-L212

import Mathlib
import Definitions.hex_a4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionChart
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfIsGrpPullback
import Definitions.hex_ca.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvBaseChange
import Definitions.hex_1f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivPullEqVPull
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFrameAtFieldPoint
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open CategoryTheory Limits AlgebraicGeometry NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.TanSec GlobalTheory.TanSec.Glue
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.Conormal GlobalTheory.DualPull
open GlobalTheory.Twist (resM resM_resM resM_self app_resM resM_smul)
open ReciprocityTheory.ChartRestriction.G.Pdiv (specO)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  (Z : LocM.Mdl Y i₀)

theorem GlobalTheory.TanSec.Glue.appLE_dualApp_sec (a : Fin Z.m) {v : Sp (DualNumber Γ(Z.X, (Z.U a).1)) ⟶ (Y Z.i).t.G.left}
    (hv : IsTanAtG (Y Z.i).t (Z.chart a ≫ Z.π) v) {k : Type} [Field k] (φ : Γ(Z.X, (Z.U a).1) →+* k) {g : Sp k ⟶ Z.X}
    (hg : spMap φ ≫ Z.chart a = g) {y : Sp k ⟶ (Y Z.i).X} (hy : g ≫ Z.π = y)
    (hv' : IsTanAtG (Y Z.i).t y (spMap (Formalism.L2.Pj.dualMap φ) ≫ v)) {V : (Y Z.i).X.Opens} (hV : ⊤ ≤ y ⁻¹ᵁ V)
    (s : Γ(omega (Y Z.i).t.G, V)) {T : Z.X.Opens} (hT : T ≤ (Z.U a).1) (hTV : T ≤ Z.π ⁻¹ᵁ V) (hgT : ⊤ ≤ g ⁻¹ᵁ T) :
    (Scheme.ΓSpecIso (.of k)).hom (g.appLE T ⊤ hgT (dualApp (TanSec.sec Z a v) hT (pullbackSections Z.π _ hTV s))) =
      tanEv (Y Z.i).t hv' hV s := by sorry
