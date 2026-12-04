-- Prove2me | Theorems.hex_e9.hex_ff.Thm_GroundTheory_Global_HeckeCharacter_adelicFourier_testFunction_zero_of_forall
-- name    : GroundTheory.Global.HeckeCharacter.adelicFourier_testFunction_zero_of_forall
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:45.922854+00:00
-- url     : https://prove2.me/theorems/e9ffff98-9464-58f7-996e-c1f2ed796ee8
-- title:
--   Hecke Character: adelic Fourier test Function zero of forall
-- statement:
--   The Hecke Character construction uses the adelic Fourier test Function zero of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheorem.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheorem.lean#L83-L86

import Mathlib
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
variable {χ} {τ : ℝ}
  (hτ : ∀ x : IdeleGroup K, (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I))
include hτ

theorem GroundTheory.Global.HeckeCharacter.adelicFourier_testFunction_zero_of_forall :
    adelicFourier K χ.testFunction 0 = χ.fourierConst χ.conductorDifferentIdele := by sorry
