-- Prove2me | Theorems.hex_e7.hex_7b.Thm_UpperTheory_Cb_StagedBaseChange_fp_stage
-- name    : UpperTheory.Cb.StagedBaseChange.fp_stage
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:30:59.342011+00:00
-- url     : https://prove2.me/theorems/e77b1f18-1982-58b7-8705-6b669eb82641
-- title:
--   Staged Base Change: fp stage
-- statement:
--   The Staged Base Change construction uses the fp stage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/IsOpenImmersionInclusionOfPiecewise.lean#L172-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/IsOpenImmersionInclusionOfPiecewise.lean#L172-L175

import Mathlib
import Definitions.hex_5d.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclPiecePf
import Definitions.hex_92.hex_6c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitOfCofilteredAffineBaseChangeSquares
import Definitions.hex_28.hex_f5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitCompactOfCofilteredCartesianAffineTransitio
import Definitions.hex_50.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsOpenImmersionInclusionOfPiecewise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf LateralTheory.E.LeafInclDescendPf LateralTheory.E.LeafInclPiecePf
open UpperTheory UpperTheory.Cb UpperTheory.Cb.StagedBaseChange
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem UpperTheory.Cb.StagedBaseChange.fp_stage {E : Scheme.{0}} {A : Type} [CommRing A] (p : E ⟶ Sp A) (hp : FP p) :
    CompactSpace E ∧ QuasiSeparatedSpace E := by sorry
