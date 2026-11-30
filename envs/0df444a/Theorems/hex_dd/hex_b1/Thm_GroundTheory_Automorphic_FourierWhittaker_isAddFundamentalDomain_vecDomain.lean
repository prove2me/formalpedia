-- Prove2me | Theorems.hex_dd.hex_b1.Thm_GroundTheory_Automorphic_FourierWhittaker_isAddFundamentalDomain_vecDomain
-- name    : GroundTheory.Automorphic.FourierWhittaker.isAddFundamentalDomain_vecDomain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:01:17.443526+00:00
-- url     : https://prove2.me/theorems/ddb18f87-e654-55d9-8171-b459e70a761e
-- title:
--   Fourier Whittaker: is Add Fundamental Domain vec Domain
-- statement:
--   The Fourier Whittaker construction uses the is Add Fundamental Domain vec Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L63-L66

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

theorem GroundTheory.Automorphic.FourierWhittaker.isAddFundamentalDomain_vecDomain :
    IsAddFundamentalDomain (vecLattice K ι) (vecDomain K ι) (vecMeasure K ι) := by sorry
