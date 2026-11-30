-- Prove2me | Theorems.hex_fc.hex_3d.Thm_LateralTheory_E_LeafDimBoundPf_dim_affineOpen
-- name    : LateralTheory.E.LeafDimBoundPf.dim_affineOpen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:51:37.458773+00:00
-- url     : https://prove2.me/theorems/fc3dc2d5-70f4-55ed-b656-8fcfbba51f1d
-- title:
--   Leaf Dim Bound Pf: dim affine Open
-- statement:
--   The Leaf Dim Bound Pf construction uses the dim affine Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDimBoundPf.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDimBoundPf.lean#L30-L35

import Definitions.hex_23.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendVCut
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_ae.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_LeafDimBoundPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafDimBoundPf

theorem LateralTheory.E.LeafDimBoundPf.dim_affineOpen {X : Scheme.{0}} {V : X.Opens} (hV : IsAffineOpen V) :
    topologicalKrullDim (V : Set X) = ringKrullDim Γ(X, V) := by sorry
