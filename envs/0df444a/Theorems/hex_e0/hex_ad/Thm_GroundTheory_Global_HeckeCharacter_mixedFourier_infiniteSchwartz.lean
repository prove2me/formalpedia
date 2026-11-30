-- Prove2me | Theorems.hex_e0.hex_ad.Thm_GroundTheory_Global_HeckeCharacter_mixedFourier_infiniteSchwartz
-- name    : GroundTheory.Global.HeckeCharacter.mixedFourier_infiniteSchwartz
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:45:26.282298+00:00
-- url     : https://prove2.me/theorems/e0ad0b9f-194b-510d-a9ab-ff8425845f02
-- title:
--   Hecke Character: mixed Fourier infinite Schwartz
-- statement:
--   The Hecke Character construction uses the mixed Fourier infinite Schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierInfinite.lean#L68-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierInfinite.lean#L68-L113

import Mathlib
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_42.hex_99.Def_GroundTheory_GlobalFields_TateThesis_GaussianComplexFourier
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_21.hex_25.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace MeasureTheory Complex ComplexConjugate NumberField.mixedEmbedding
open scoped Real FourierTransform Classical
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.mixedFourier_infiniteSchwartz (y : mixedSpace K) :
    mixedFourier K χ.infiniteSchwartz y =
      (∏ w, (-I) ^ (χ.infiniteWeight w).natAbs) * (χ⁻¹).infiniteSchwartz y := by sorry
