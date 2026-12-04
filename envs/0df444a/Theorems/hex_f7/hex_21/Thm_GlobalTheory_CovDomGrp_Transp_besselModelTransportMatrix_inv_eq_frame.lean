-- Prove2me | Theorems.hex_f7.hex_21.Thm_GlobalTheory_CovDomGrp_Transp_besselModelTransportMatrix_inv_eq_frame
-- name    : GlobalTheory.CovDomGrp.Transp.besselModelTransportMatrix_inv_eq_frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:17:39.432968+00:00
-- url     : https://prove2.me/theorems/f7213f39-91cd-550f-bcf7-1d48d12069fe
-- title:
--   Transp: bessel Model Transport Matrix inv eq frame
-- statement:
--   The Transp construction uses the bessel Model Transport Matrix inv eq frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelTransportConjPlaceMatrices.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelTransportConjPlaceMatrices.lean#L20-L22

import Mathlib
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordEquivSymmApply
import Definitions.hex_db.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTransportIsometryFrameAdapted
import Definitions.hex_35.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelTransportConjPlaceMatrices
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
open GlobalTheory GlobalTheory.CovDomGrp GlobalTheory.CovDomGrp.Transp

theorem GlobalTheory.CovDomGrp.Transp.besselModelTransportMatrix_inv_eq_frame {D : D7} (X : HidaSetting D) {θ : ℝ} (C : Choice X θ) (w : InfinitePlace D.host.E) :
    (A0 X C w)⁻¹ = (X.B.I.P (vOf X (tauOf D w)) * C.Q (tauOf D w)).submatrix (ci X) id := by sorry
