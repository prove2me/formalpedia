-- Prove2me | Theorems.hex_f5.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_eq_homOfSection_bcacf5c0973f
-- name    : P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_eq_homOfSection_bcacf5c0973f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:13:52.081922+00:00
-- url     : https://prove2.me/theorems/f5fc867e-8d3c-539f-89b0-10be074825cf
-- title:
--   P2 M Ground Theory Heights  Heights Model Pullback Basis eq hom Of Section bcacf5c0973f: P2 M Ground Theory Heights  Heights Model Pullback Basis eq hom Of Section bcacf5c0973f
-- statement:
--   The P2 M Ground Theory Heights  Heights Model Pullback Basis eq hom Of Section bcacf5c0973f construction uses the P2 M Ground Theory Heights  Heights Model Pullback Basis eq hom Of Section bcacf5c0973f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L51-L59

import Mathlib
import Definitions.hex_6e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PullbackBasis
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.Model.PullbackBasis
variable {X : Scheme.{u}}

theorem P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_eq_homOfSection_bcacf5c0973f {N : X.Modules} (φ : structureModule X ⟶ N) {W : X.Opens} (hW : ⊤ ≤ W) :
    φ = homOfSection N hW (φ.app W (unitFn W 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«PullbackBasis».«eq_homOfSection» := P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_eq_homOfSection_bcacf5c0973f
