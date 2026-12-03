-- Prove2me | Theorems.hex_f7.hex_a2.Thm_GroundTheory_Automorphic_Spherical_algebraMap_smul_fixedVectors
-- name    : GroundTheory.Automorphic.Spherical.algebraMap_smul_fixedVectors
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:32:56.716852+00:00
-- url     : https://prove2.me/theorems/f7a23c4f-a379-5b71-83cd-cdc46f5a4e90
-- title:
--   Spherical: algebra Map smul fixed Vectors
-- statement:
--   The Spherical construction uses the algebra Map smul fixed Vectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L179-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L179-L188

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra HeckeAlgebraLevel AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.algebraMap_smul_fixedVectors {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (c : ℂ) (v : fixedVectors ρ (integralGL F n)) :
    (algebraMap ℂ (SphericalHecke μ (F := F) (n := n)) c) • v = c • v := by sorry
