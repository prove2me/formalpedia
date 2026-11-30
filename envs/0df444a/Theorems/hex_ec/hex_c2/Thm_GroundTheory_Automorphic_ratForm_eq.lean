-- Prove2me | Theorems.hex_ec.hex_c2.Thm_GroundTheory_Automorphic_ratForm_eq
-- name    : GroundTheory.Automorphic.ratForm_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:45:24.832144+00:00
-- url     : https://prove2.me/theorems/ecc24b69-d712-53a1-9ae8-8e205f27b27f
-- title:
--   Automorphic: rat Form eq
-- statement:
--   The Automorphic construction uses the rat Form eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/IsIntegralVecCoordsOfRatCoordsSingle.lean#L138-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/IsIntegralVecCoordsOfRatCoordsSingle.lean#L138-L167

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
variable (H)

theorem GroundTheory.Automorphic.ratForm_eq (θ : K) (x y : ι → K ⊗[K] E) :
    ratForm H θ x y = ratCoords b x ⬝ᵥ (ratGram H b θ *ᵥ ratCoords b y) := by sorry
