-- Prove2me | Theorems.hex_e3.hex_25.Thm_GroundTheory_Automorphic_FourierWhittaker_adelicChar_finiteAdeleInr_algebraMap
-- name    : GroundTheory.Automorphic.FourierWhittaker.adelicChar_finiteAdeleInr_algebraMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:02:22.47827+00:00
-- url     : https://prove2.me/theorems/e325635b-e1a6-514a-8e13-7b30421ef9c4
-- title:
--   Fourier Whittaker: adelic Char finite Adele Inr algebra Map
-- statement:
--   The Fourier Whittaker construction uses the adelic Char finite Adele Inr algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L116-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L116-L131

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

theorem GroundTheory.Automorphic.FourierWhittaker.adelicChar_finiteAdeleInr_algebraMap (q : K) :
    GroundTheory.Global.adelicChar K
      (GroundTheory.Global.finiteAdeleInr (algebraMap K (FiniteAdeleRing (𝓞 K) K) q)) =
      𝐞 (Algebra.trace ℚ K q : ℝ) := by sorry
