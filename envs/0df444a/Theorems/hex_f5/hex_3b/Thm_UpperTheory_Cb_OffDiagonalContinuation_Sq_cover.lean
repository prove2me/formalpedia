-- Prove2me | Theorems.hex_f5.hex_3b.Thm_UpperTheory_Cb_OffDiagonalContinuation_Sq_cover
-- name    : UpperTheory.Cb.OffDiagonalContinuation.Sq.cover
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:39:17.762158+00:00
-- url     : https://prove2.me/theorems/f53b460d-874c-5e41-ab04-e6537e3c0545
-- title:
--   Sq: cover
-- statement:
--   The Sq construction uses the cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/OffDiagonalContinuationInductive.lean#L133-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/OffDiagonalContinuationInductive.lean#L133-L136

import Mathlib
import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_b5.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPfFive
import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
import Definitions.hex_ee.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMayerVietorisConnectingExact
import Definitions.hex_11.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtalePurityFreeCover
import Definitions.hex_e9.hex_59.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_OffDiagonalContinuationInductive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity
open UpperTheory UpperTheory.Cb UpperTheory.Cb.OffDiagonalContinuation
universe u
attribute [instance] Sys.g Sys.l
variable {J : Type} [SmallCategory J]
variable {X : Scheme.{0}} {U V W P : X.Opens}

theorem UpperTheory.Cb.OffDiagonalContinuation.Sq.cover (c : Sq U V W P) (R : Type) [CommRing R] :
    Cover2 R (sch.map (X.homOfLE c.uw)) (sch.map (X.homOfLE c.vw)) := by sorry
