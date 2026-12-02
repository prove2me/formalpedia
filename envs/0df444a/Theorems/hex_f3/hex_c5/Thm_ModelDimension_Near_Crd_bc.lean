-- Prove2me | Theorems.hex_f3.hex_c5.Thm_ModelDimension_Near_Crd_bc
-- name    : ModelDimension.Near.Crd.bc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T13:03:52.317924+00:00
-- url     : https://prove2.me/theorems/f3c58cdc-c865-5c00-ae64-4585995e9572
-- title:
--   Crd: bc
-- statement:
--   The Crd construction uses the bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/IsTanIff.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/IsTanIff.lean#L68-L76

import Mathlib
import Definitions.hex_ec.hex_46.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CombComb
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv
import Definitions.hex_6b.hex_5c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjEmbRtOfNe
import Definitions.hex_e0.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompleteDvrPullbackSemiabelianStatement
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Definitions.hex_fb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartFiniteType
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_41.hex_7a.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_IsTanIff
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)
  {R R' : Type} [CommRing R] [CommRing R']
variable {U : Y.X.Opens} (hU : IsAffineOpen U) {n : ℕ} (v₀ : Fin n → (Sp (DualNumber Γ(Y.X, U)) ⟶ Y.t.G.left))
variable {Y hU v₀}

theorem ModelDimension.Near.Crd.bc (ψ : R →+* R') {f : Γ(Y.X, U) →+* R} {cv : Fin n → R} {w : Sp (DualNumber R) ⟶ Y.t.G.left}
    (h : Crd Y hU v₀ f cv w) : Crd Y hU v₀ (ψ.comp f) (fun j => ψ (cv j)) (spMap (dualMapR ψ) ≫ w) := by sorry
