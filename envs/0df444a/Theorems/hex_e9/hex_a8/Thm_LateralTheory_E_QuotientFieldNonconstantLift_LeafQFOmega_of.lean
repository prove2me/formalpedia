-- Prove2me | Theorems.hex_e9.hex_a8.Thm_LateralTheory_E_QuotientFieldNonconstantLift_LeafQFOmega_of
-- name    : LateralTheory.E.QuotientFieldNonconstantLift.LeafQFOmega_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:00:21.326687+00:00
-- url     : https://prove2.me/theorems/e9a8a04b-e5a0-57da-bc72-0f2d0310793a
-- title:
--   Quotient Field Nonconstant Lift: Leaf QFOmega of
-- statement:
--   The Quotient Field Nonconstant Lift construction uses the Leaf QFOmega of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/QuotientFieldNonconstantLift.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/QuotientFieldNonconstantLift.lean#L48-L59

import Definitions.hex_24.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LeafReducedSmooth
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteOfIsClosedOfFiniteInterClosedPoints
import Definitions.hex_f7.hex_d3.Def_Development_EtaleCohomology_EtaleSheaves_QuotientFieldNonconstantLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.QuotientFieldNonconstantLift

theorem LateralTheory.E.QuotientFieldNonconstantLift.LeafQFOmega_of (hC : LeafCurveSmall) (hL : LeafLiftNonconst) :
    LateralTheory.E.QuasiFiniteDescent.LeafQFOmega := by sorry
