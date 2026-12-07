-- Prove2me | Theorems.hex_f0.hex_6f.Thm_GlobalTheory_TrueGeo_OfModel_w_indep
-- name    : GlobalTheory.TrueGeo.OfModel.w_indep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:39:31.876996+00:00
-- url     : https://prove2.me/theorems/f06f1fdb-710e-575a-bc3c-115cd91b0eea
-- title:
--   Of Model: w indep
-- statement:
--   The Of Model construction uses the w indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValAtAlgebraMap.lean#L85-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValAtAlgebraMap.lean#L85-L111

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.OfModel
variable {F : Type} [Field F] [NumberField F]
variable {Y : Var F} (M : TrueGeo.Model Y) (B : LB M.X)

theorem GlobalTheory.TrueGeo.OfModel.w_indep {Δ : Y.Dv} {r : (B.pull M.j).ι → Y.Fnˣ} (hr : Presents Δ (B.pull M.j) r)
    {v : HeightOneSpectrum (𝓞 F)} (e : Ext v) (y : AlgPt Y) (yt : Sp e.O ⟶ M.X)
    (h : spMap e.O.subtype ≫ yt = y.1 ≫ M.j) {i i' : (B.pull M.j).ι} (hi : ⊤ ≤ yt ⁻¹ᵁ B.U (i PUnit.unit))
    (hi' : ⊤ ≤ yt ⁻¹ᵁ B.U (i' PUnit.unit)) :
    e.w (valAt y.1 (((eqn Δ (below y.1))⁻¹ * r i : Y.Fnˣ) : Y.Fn)) =
      e.w (valAt y.1 (((eqn Δ (below y.1))⁻¹ * r i' : Y.Fnˣ) : Y.Fn)) := by sorry
