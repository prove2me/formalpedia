-- Prove2me | Theorems.hex_fc.hex_ec.Thm_GlobalTheory_LineNorm_Glue_IsChart_w_div_le
-- name    : GlobalTheory.LineNorm.Glue.IsChart.w_div_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:20:30.015197+00:00
-- url     : https://prove2.me/theorems/fcecd732-7fbd-5d1f-9e3a-d7af2b2fd038
-- title:
--   Is Chart: w div le
-- statement:
--   The Is Chart construction uses the w div le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FromModelOfLocMax.lean#L129-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FromModelOfLocMax.lean#L129-L148

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_f9.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelRefinementGeneratingStatement
import Definitions.hex_b5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularOfValuationBoundedAtPointsStatement
import Definitions.hex_3a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModelFunctionFieldCompatibility
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_5c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMax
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open GlobalTheory.LineNorm GlobalTheory.TrueGeo.SmallSec
open GlobalTheory GlobalTheory.LineNorm GlobalTheory.LineNorm.Glue
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {Δ : Y.Dv} {t : Y.X → Y.Fnˣ} {φ : PtFn Y}

theorem GlobalTheory.LineNorm.Glue.IsChart.w_div_le (ht : ∀ y, Δ.IsEqn y (t y)) {N : TrueGeo.Model Y} {D : ℕ} {W W' : N.X.Opens}
    {r r' : Y.Fnˣ} (h : IsChart N Δ t φ D W r) (h' : IsChart N Δ t φ D W' r')
    {v : HeightOneSpectrum (𝓞 F)} {e : Ext v} {y : AlgPt Y} {yt : Sp e.O ⟶ N.X}
    (hc : spMap e.O.subtype ≫ yt = y.1 ≫ N.j) (hW : ⊤ ≤ yt ⁻¹ᵁ (W ⊓ W')) :
    e.w (valAt y.1 ((r : Y.Fn) / (r' : Y.Fn))) ≤ 1 := by sorry
