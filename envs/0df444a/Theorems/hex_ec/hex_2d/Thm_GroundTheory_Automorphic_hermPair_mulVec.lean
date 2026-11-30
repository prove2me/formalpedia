-- Prove2me | Theorems.hex_ec.hex_2d.Thm_GroundTheory_Automorphic_hermPair_mulVec
-- name    : GroundTheory.Automorphic.hermPair_mulVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T23:35:49.275845+00:00
-- url     : https://prove2.me/theorems/ec2d2bd9-1423-46e3-82ce-60d897571dcd
-- title:
--   Automorphic: herm Pair mul Vec
-- statement:
--   The Automorphic construction uses the herm Pair mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/HermTraceSelfOfHermValue.lean#L138-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/HermTraceSelfOfHermValue.lean#L138-L148

import Mathlib
import Definitions.hex_0a.hex_d7.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_Anisotropic
import Definitions.hex_4b.hex_93.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_HermTraceSelfOfHermValue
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
open Module Matrix TensorProduct
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] (H : Matrix ι ι E)
variable (K) (R : Type*) [CommRing R] [Algebra K R]
variable {K H R}
variable [DecidableEq ι]

theorem GroundTheory.Automorphic.hermPair_mulVec (g : unitaryPoints K E H R) (x y : ι → R ⊗[K] E) :
    hermPair K H R (unitaryMat g *ᵥ x) (unitaryMat g *ᵥ y) = hermPair K H R x y := by sorry
