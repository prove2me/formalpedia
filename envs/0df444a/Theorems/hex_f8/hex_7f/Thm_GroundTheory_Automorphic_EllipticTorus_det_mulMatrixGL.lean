-- Prove2me | Theorems.hex_f8.hex_7f.Thm_GroundTheory_Automorphic_EllipticTorus_det_mulMatrixGL
-- name    : GroundTheory.Automorphic.EllipticTorus.det_mulMatrixGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:44:09.358963+00:00
-- url     : https://prove2.me/theorems/f87f527b-a258-5797-9f7d-809c74fd8c2b
-- title:
--   Elliptic Torus: det mul Matrix GL
-- statement:
--   The Elliptic Torus construction uses the det mul Matrix GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/EllipticTorusNorm.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/EllipticTorusNorm.lean#L48-L53

import Mathlib
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_6f.hex_39.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_EllipticTorusNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Global.AdeleBaseChange GroundTheory.Automorphic.GJMatrix
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
open GroundTheory.Automorphic.EllipticTorus
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem GroundTheory.Automorphic.EllipticTorus.det_mulMatrixGL (x : (𝔸[L])ˣ) :
    ((Matrix.GeneralLinearGroup.det (mulMatrixGL (K := K) x) : (𝔸[K])ˣ) : 𝔸[K]) =
      Algebra.norm 𝔸[K] (x : 𝔸[L]) := by sorry
