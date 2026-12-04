-- Prove2me | Theorems.hex_ea.hex_30.Thm_GlobalTheory_CovDomGrp_coordMat_place
-- name    : GlobalTheory.CovDomGrp.coordMat_place
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:16:57.398567+00:00
-- url     : https://prove2.me/theorems/ea30465f-5d0e-5f7d-acff-cae9440bba20
-- title:
--   Cov Dom Grp: coord Mat place
-- statement:
--   The Cov Dom Grp construction uses the coord Mat place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalIsometryCoordinateMatrixRealPlace.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalIsometryCoordinateMatrixRealPlace.lean#L9-L37

import Mathlib
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordEquivSymmApply
import Definitions.hex_d6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryCoordinateMatrixRealPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom GlobalTheory.CovDomGrp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CovDomGrp

theorem GlobalTheory.CovDomGrp.coordMat_place : ∀ {D : D7} (X : HidaSetting D) {x : X.B.I.GA} (n : (VS D).V ≃ₗ[D.host.E] (VS D).V) (γ : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) D.host.E), Formalism.L2.SG.TermOp.RatLink X x n → (∀ y, crdH X (n y) = γ *ᵥ crdH X y) → ∀ τ : D.what₂.Tau, γ.map (embS D τ) = (X.B.I.P (vOf X τ) * uMat (x.1 (vOf X τ)) * (X.B.I.P (vOf X τ))⁻¹).submatrix (ci X) (ci X) := by sorry
