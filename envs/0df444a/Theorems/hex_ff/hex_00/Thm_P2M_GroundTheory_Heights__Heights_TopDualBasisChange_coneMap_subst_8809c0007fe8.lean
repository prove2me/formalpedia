-- Prove2me | Theorems.hex_ff.hex_00.Thm_P2M_GroundTheory_Heights__Heights_TopDualBasisChange_coneMap_subst_8809c0007fe8
-- name    : P2M_GroundTheory_Heights__Heights_TopDualBasisChange_coneMap_subst_8809c0007fe8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:42:25.616152+00:00
-- url     : https://prove2.me/theorems/ff00a060-5c9e-567a-8e47-e29c9ec38185
-- title:
--   P2 M Ground Theory Heights  Heights Top Dual Basis Change cone Map subst 8809c0007fe8: P2 M Ground Theory Heights  Heights Top Dual Basis Change cone Map subst 8809c0007fe8
-- statement:
--   The P2 M Ground Theory Heights  Heights Top Dual Basis Change cone Map subst 8809c0007fe8 construction uses the P2 M Ground Theory Heights  Heights Top Dual Basis Change cone Map subst 8809c0007fe8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopBasisChange.lean#L77-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopBasisChange.lean#L77-L95

import Mathlib
import Definitions.hex_4e.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopBasisChange
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_db.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopBasisChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.TopDualBasisChange
variable {T T₂ : Type} [Fintype T] [DecidableEq T] [Fintype T₂] [DecidableEq T₂]
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F : HermLattice K i}
omit [DecidableEq T] [Fintype T₂] [DecidableEq T₂]

theorem P2M_GroundTheory_Heights__Heights_TopDualBasisChange_coneMap_subst_8809c0007fe8 {A : Matrix T T₂ ℤ} {b : Module.Basis T ℤ (dualLattice F)}
    {b₂ : Module.Basis T₂ ℤ (dualLattice F)}
    (hA : ∀ s j, (b₂ s : Fin i → K) j = ∑ t, (A t s : K) * (b t : Fin i → K) j)
    (f : MRing (dualBlocks T₂)) :
    mConeMap (dualLatticeCoord b) (intCoordSubst A f) = mConeMap (dualLatticeCoord b₂) f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TopDualBasisChange».«coneMap_subst» := P2M_GroundTheory_Heights__Heights_TopDualBasisChange_coneMap_subst_8809c0007fe8
