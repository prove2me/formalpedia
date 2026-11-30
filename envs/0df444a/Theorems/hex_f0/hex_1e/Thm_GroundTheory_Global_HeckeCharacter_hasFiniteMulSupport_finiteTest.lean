-- Prove2me | Theorems.hex_f0.hex_1e.Thm_GroundTheory_Global_HeckeCharacter_hasFiniteMulSupport_finiteTest
-- name    : GroundTheory.Global.HeckeCharacter.hasFiniteMulSupport_finiteTest
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:08:20.586694+00:00
-- url     : https://prove2.me/theorems/f01e5188-c552-5a02-83a5-1ce27adebf15
-- title:
--   Hecke Character: has Finite Mul Support finite Test
-- statement:
--   The Hecke Character construction uses the has Finite Mul Support finite Test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFinite.lean#L134-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFinite.lean#L134-L140

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.hasFiniteMulSupport_finiteTest (x : FiniteAdeleRing (𝓞 K) K) :
    Function.HasFiniteMulSupport fun v ↦ χ.finiteTest v (x v) := by sorry
