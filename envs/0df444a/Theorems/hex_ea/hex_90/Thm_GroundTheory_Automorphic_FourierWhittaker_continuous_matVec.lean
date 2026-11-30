-- Prove2me | Theorems.hex_ea.hex_90.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_matVec
-- name    : GroundTheory.Automorphic.FourierWhittaker.continuous_matVec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:01:07.071048+00:00
-- url     : https://prove2.me/theorems/ea9018ea-a2d7-5a02-b0fa-50147d27cc5e
-- title:
--   Fourier Whittaker: continuous mat Vec
-- statement:
--   The Fourier Whittaker construction uses the continuous mat Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L175-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L175-L178

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι]
variable {K ι}
variable [DecidableEq ι]

theorem GroundTheory.Automorphic.FourierWhittaker.continuous_matVec (M : Matrix ι ι K) : Continuous (matVec M) := by sorry
