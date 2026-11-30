-- Prove2me | Theorems.hex_ee.hex_81.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_coordEquiv_smul_557d43a6e109
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_coordEquiv_smul_557d43a6e109
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:29:48.436788+00:00
-- url     : https://prove2.me/theorems/ee81fe46-9e1e-5dc9-8466-d3b96005f2e7
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume coord Equiv smul 557d43a6e109: P2 M Ground Theory Heights  Heights Finite Covolume coord Equiv smul 557d43a6e109
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume coord Equiv smul 557d43a6e109 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume coord Equiv smul 557d43a6e109 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L54-L58

import Mathlib
import Definitions.hex_92.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsAdelicLattices
import Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
import Definitions.hex_16.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_RelIndexNeZeroAndLeOfNsmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Automorphic
open scoped Pointwise
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_coordEquiv_smul_557d43a6e109 (v : Basis ι E W) (e : E) (x : W) :
    coordEquiv F v (e • x) = ((1 : F) ⊗ₜ[F] e) • coordEquiv F v x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«coordEquiv_smul» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_coordEquiv_smul_557d43a6e109
