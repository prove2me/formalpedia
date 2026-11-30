-- Prove2me | Theorems.hex_dc.hex_31.Thm_GroundTheory_Automorphic_FourierWhittaker_adelicChar_pair_finiteAdeleInr
-- name    : GroundTheory.Automorphic.FourierWhittaker.adelicChar_pair_finiteAdeleInr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:02:20.475207+00:00
-- url     : https://prove2.me/theorems/dc31c0c2-328a-57f8-be9d-88a31602fca4
-- title:
--   Fourier Whittaker: adelic Char pair finite Adele Inr
-- statement:
--   The Fourier Whittaker construction uses the adelic Char pair finite Adele Inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L143-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L143-L152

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

theorem GroundTheory.Automorphic.FourierWhittaker.adelicChar_pair_finiteAdeleInr {ξ : ι → K} (hξ : IsDual ξ)
    {z : ι → FiniteAdeleRing (𝓞 K) K} (hz : ∀ i, z i ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 K) K) :
    GroundTheory.Global.adelicChar K (pair ξ fun i => GroundTheory.Global.finiteAdeleInr (z i)) = 1 := by sorry
