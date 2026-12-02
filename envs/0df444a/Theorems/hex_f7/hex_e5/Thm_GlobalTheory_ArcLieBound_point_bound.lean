-- Prove2me | Theorems.hex_f7.hex_e5.Thm_GlobalTheory_ArcLieBound_point_bound
-- name    : GlobalTheory.ArcLieBound.point_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:09:13.907551+00:00
-- url     : https://prove2.me/theorems/f7e54957-6ad4-5734-b13d-77e651bed204
-- title:
--   Arc Lie Bound: point bound
-- statement:
--   The Arc Lie Bound construction uses the point bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormDiagTangentUnitFrameHolomorphicArcLe.lean#L182-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormDiagTangentUnitFrameHolomorphicArcLe.lean#L182-L291

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CabsDiagEqOne
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcNilpotent
import Definitions.hex_d4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormSumSmul
import Definitions.hex_36.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormDiagTangentUnitFrameHolomorphicArcLe
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries Matrix
open GlobalTheory GlobalTheory.ArcLieBound
open GlobalTheory.FrameNormLie GlobalTheory.FrameNorm
set_option maxHeartbeats 1000000

theorem GlobalTheory.ArcLieBound.point_bound {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ} {σ : c.F →+* ℂ}
    {U : Formalism.L2.PjFree.Unf Xo c σ r} (Uw : UnfWit U) (hσ : Formalism.L2.PjFree.GoodEmb c σ) (hU : Formalism.L2.PjFree.IsUnf U)
    (k : U.Comp) (x : (U.X k).dom) (hx : IsUnitFr (U.X k) x.1) (i₀ : Fin Uw.F.n)
    (P' : (Uw.F.Di i₀).La →+ (Fin Uw.g → ℂ))
    (p' : IsPeriod (Uw.F.Di i₀) (fun j => Formalism.L2.PjFree.relab c σ (Uw.e j).1) P') (y : FrPt Xo c (CAt σ))
    (z : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (Fin Uw.g → ℂ)) (hy : AnLie Uw.F i₀ P' y z) (t : Ix Dw → (CAt σ)ˣ)
    (hB : FrBor t (U.un k x) y) (Hm : Matrix (Fin Uw.g) (Fin Uw.g) ℂ) (hR : IsRiem Uw.F i₀ P' Hm)
    (τ : E →+* ℂ) (i : Fin (Dw.mult τ)) :
    ∃ ρ : E →+* ℂ, 0 < 2 * (ρ (-(U.X k).ξ0)).im ∧
      2 * (ρ (-(U.X k).ξ0)).im * ‖Formalism.L2.PjFree.toC (t (some ⟨τ, i⟩) : CAt σ)‖ ^ 2 ≤
        (hermForm Hm (z τ i) (z τ i)).re := by sorry
