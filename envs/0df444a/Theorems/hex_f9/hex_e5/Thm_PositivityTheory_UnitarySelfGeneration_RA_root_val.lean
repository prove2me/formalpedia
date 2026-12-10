-- Prove2me | Theorems.hex_f9.hex_e5.Thm_PositivityTheory_UnitarySelfGeneration_RA_root_val
-- name    : PositivityTheory.UnitarySelfGeneration.RA.root_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T19:39:06.280208+00:00
-- url     : https://prove2.me/theorems/f9e59b1a-18d5-55f0-b5c1-9cb0b70cae2a
-- title:
--   RA: root val
-- statement:
--   The RA construction uses the root val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/YReadArchC.lean#L26-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/YReadArchC.lean#L26-L63

import Mathlib
import Definitions.hex_e6.hex_5a.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_YReadArchA
import Definitions.hex_59.hex_30.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_YReadArchB
import Definitions.hex_66.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompactificationCompEquivStatement
import Definitions.hex_eb.hex_54.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_YReadArchC
import Theorems.hex_dd.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Small_ReadFinTest_hasVal_unique
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_4e.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hasVal_unique
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open AlgebraicGeometry CategoryTheory
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.RA
open GlobalTheory.CompanionTheory.Ar.Rec.FinRd
open GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest (hasVal_unique)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {SS : Finset ℕ} {RM : Top.RootModel (CMType H) (Dw.p + Dw.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))} {Fx : FixedData Y Sys}
  {Or : RootOrigin Y SS RM Fx}

theorem PositivityTheory.UnitarySelfGeneration.RA.root_val {Fr : Small.GenFrame Or} {A : Subring RM.Ω} (hG : GoodRing Fr A) {z : (Σ k, RM.ι k) → ℂ}
    (hz : z ∈ Small.ptsOver ℂ (mCoordIdeal RM.y)) (ev : A →+* ℂ)
    (hev : ∀ x : A, Small.HasVal RM.y 0 (x : RM.Ω) z (ev x)) {zC : Sp ℂ ⟶ Or.𝔐.X}
    (hc : CoordsAt Or.𝔐.ξ RM.y zC z) (hI : Or.𝔐.Interior zC) (ρ : RootIx Dw) {ν : ℝ}
    (hν : Or.𝔐.M.IsGrNorm Or.𝔐.t.PP.L (Or.𝔐.V (HodgeCpt.rootIdx Dw ρ).1) (Or.Fl.b (HodgeCpt.rootIdx Dw ρ).1)
      (HodgeCpt.rootIdx Dw ρ).2 zC 1 ν) :
    (∃ w : ℂ, Small.HasVal RM.y (RM.xdeg ρ) (Or.e ρ)⁻¹ z w ∧
      ‖w‖ = ν ^ HodgeCpt.rootSgn Dw ρ * (Or.sing ρ).h z) ∧
    (Or.sing ρ).h (fun p => starRingEnd ℂ (z p)) = (Or.sing ρ).h z := by sorry
