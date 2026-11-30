-- Prove2me | Theorems.hex_e2.hex_5a.Thm_GroundTheory_Automorphic_FourierWhittaker_adelicChar_pair_torusPt_single
-- name    : GroundTheory.Automorphic.FourierWhittaker.adelicChar_pair_torusPt_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:08:13.082495+00:00
-- url     : https://prove2.me/theorems/e25a4c88-6258-546b-81f1-b975bd073f21
-- title:
--   Fourier Whittaker: adelic Char pair torus Pt single
-- statement:
--   The Fourier Whittaker construction uses the adelic Char pair torus Pt single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L40-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L40-L56

import Mathlib
import Definitions.hex_aa.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain
  Module
open scoped NumberField.AdeleRing FourierTransform Real
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.FourierWhittaker.adelicChar_pair_torusPt_single [DecidableEq ι] (ξ : ι → K) (p : ι × BIdx K) (s : ℝ) :
    GroundTheory.Global.adelicChar K (pair ξ (torusPt (Pi.single p s))) = 𝐞 (-(s * tau ξ p)) := by sorry
