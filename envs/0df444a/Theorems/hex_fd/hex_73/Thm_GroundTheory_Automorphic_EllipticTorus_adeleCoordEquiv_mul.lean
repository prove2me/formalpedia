-- Prove2me | Theorems.hex_fd.hex_73.Thm_GroundTheory_Automorphic_EllipticTorus_adeleCoordEquiv_mul
-- name    : GroundTheory.Automorphic.EllipticTorus.adeleCoordEquiv_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:43:38.324003+00:00
-- url     : https://prove2.me/theorems/fd7334ec-33df-5633-bcdb-adea94c2a349
-- title:
--   Elliptic Torus: adele Coord Equiv mul
-- statement:
--   The Elliptic Torus construction uses the adele Coord Equiv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/EllipticTorusNorm.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/EllipticTorusNorm.lean#L55-L60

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

theorem GroundTheory.Automorphic.EllipticTorus.adeleCoordEquiv_mul (x : (𝔸[L])ˣ) (y : 𝔸[L]) :
    adeleCoordEquiv K L ((x : 𝔸[L]) * y) =
      adeleCoordEquiv K L y ᵥ* (mulMatrixGL (K := K) x : Matrix _ _ 𝔸[K]) := by sorry
