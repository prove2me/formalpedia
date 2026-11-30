-- Prove2me | Theorems.hex_ec.hex_70.Thm_GroundTheory_Automorphic_FourierWhittaker_pair_add
-- name    : GroundTheory.Automorphic.FourierWhittaker.pair_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:02:22.366905+00:00
-- url     : https://prove2.me/theorems/ec701009-23c3-580a-91a9-ec8c45d2f4ac
-- title:
--   Fourier Whittaker: pair add
-- statement:
--   The Fourier Whittaker construction uses the pair add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L18-L19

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

theorem GroundTheory.Automorphic.FourierWhittaker.pair_add (ξ : ι → K) (x y : ι → 𝔸[K]) : pair ξ (x + y) = pair ξ x + pair ξ y := by sorry
