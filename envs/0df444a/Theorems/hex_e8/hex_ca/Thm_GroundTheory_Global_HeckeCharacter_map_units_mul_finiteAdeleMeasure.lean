-- Prove2me | Theorems.hex_e8.hex_ca.Thm_GroundTheory_Global_HeckeCharacter_map_units_mul_finiteAdeleMeasure
-- name    : GroundTheory.Global.HeckeCharacter.map_units_mul_finiteAdeleMeasure
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:45:24.47094+00:00
-- url     : https://prove2.me/theorems/e8caa975-a52d-5e39-9fc8-ee3bae023c11
-- title:
--   Hecke Character: map units mul finite Adele Measure
-- statement:
--   The Hecke Character construction uses the map units mul finite Adele Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L201-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L201-L217

import Mathlib
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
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

theorem GroundTheory.Global.HeckeCharacter.map_units_mul_finiteAdeleMeasure (u : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (hu : ∀ v, Valued.v ((u : FiniteAdeleRing (𝓞 K) K) v) = 1) :
    (finiteAdeleMeasure K).map (fun x ↦ (u : FiniteAdeleRing (𝓞 K) K) * x) = finiteAdeleMeasure K := by sorry
