-- Prove2me | Theorems.hex_ec.hex_7f.Thm_GroundTheory_Automorphic_FourierWhittaker_mul_mem_finiteInvDifferent
-- name    : GroundTheory.Automorphic.FourierWhittaker.mul_mem_finiteInvDifferent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:02:22.971599+00:00
-- url     : https://prove2.me/theorems/ec7f68b8-5cc9-5c3f-8412-4e2147bcb417
-- title:
--   Fourier Whittaker: mul mem finite Inv Different
-- statement:
--   The Fourier Whittaker construction uses the mul mem finite Inv Different property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L133-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L133-L136

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing FourierTransform
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.FourierWhittaker.mul_mem_finiteInvDifferent {a z : FiniteAdeleRing (𝓞 K) K}
    (ha : a ∈ GroundTheory.Global.finiteInvDifferent K) (hz : z ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 K) K) :
    z * a ∈ GroundTheory.Global.finiteInvDifferent K := by sorry
