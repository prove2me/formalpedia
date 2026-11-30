-- Prove2me | Theorems.hex_eb.hex_e5.Thm_GroundTheory_Automorphic_Anisotropic_coords_baseMap
-- name    : GroundTheory.Automorphic.Anisotropic.coords_baseMap
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T19:38:09.796049+00:00
-- url     : https://prove2.me/theorems/ebe5c8f2-fbd5-47e6-8150-87b05dc1b4e8
-- title:
--   Anisotropic: coords base Map
-- statement:
--   The Anisotropic construction uses the coords base Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicRestrict.lean#L118-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicRestrict.lean#L118-L132

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AnisotropicRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Matrix TensorProduct
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K : Type*} [Field K] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {A : Type*} [Ring A] [Algebra K A] (b : Module.Basis κ K A)
variable (R : Type*) [CommRing R] [Algebra K R]
variable {R} {R' : Type*} [CommRing R'] [Algebra K R']

theorem GroundTheory.Automorphic.Anisotropic.coords_baseMap (f : R →ₐ[K] R') (z : R ⊗[K] A) :
    coords b R' (baseMap f z) = f ∘ coords b R z := by sorry
