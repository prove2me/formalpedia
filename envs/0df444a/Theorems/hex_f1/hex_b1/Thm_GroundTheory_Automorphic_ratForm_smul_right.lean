-- Prove2me | Theorems.hex_f1.hex_b1.Thm_GroundTheory_Automorphic_ratForm_smul_right
-- name    : GroundTheory.Automorphic.ratForm_smul_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:52:19.496005+00:00
-- url     : https://prove2.me/theorems/f1b17a55-5601-55c3-b7fb-50ef6b461001
-- title:
--   Automorphic: rat Form smul right
-- statement:
--   The Automorphic construction uses the rat Form smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/IsIntegralVecCoordsOfRatCoordsSingle.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/IsIntegralVecCoordsOfRatCoordsSingle.lean#L114-L117

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_e8.hex_0a.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_GramReduction
import Definitions.hex_25.hex_ff.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_IsIntegralVecCoordsOfRatCoordsSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable (H : Matrix ι ι E)
variable {H}
omit [DecidableEq ι]

theorem GroundTheory.Automorphic.ratForm_smul_right (θ : K) (c : K) (x y : ι → K ⊗[K] E) :
    ratForm H θ x (c • y) = Algebra.trace ℚ K (c * θ * hermTrace K H K x y) := by sorry
