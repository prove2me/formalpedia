-- Prove2me | Theorems.hex_e0.hex_75.Thm_GroundTheory_Automorphic_Spherical_iwasawaExponent_out
-- name    : GroundTheory.Automorphic.Spherical.iwasawaExponent_out
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T12:29:50.898188+00:00
-- url     : https://prove2.me/theorems/e07509f1-c838-49a5-a670-eabe01abe7cd
-- title:
--   Spherical: iwasawa Exponent out
-- statement:
--   The Spherical construction uses the iwasawa Exponent out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SphericalTriangular.lean#L322-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SphericalTriangular.lean#L322-L326

import Mathlib
import Definitions.hex_fb.hex_5c.Def_GroundTheory_AutomorphicForms_SphericalSatake
import Definitions.hex_36.hex_76.Def_GroundTheory_AutomorphicForms_SphericalTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra ValuativeRel
open scoped ValuativeRel
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.iwasawaExponent_out (g : GL (Fin n) F) :
    iwasawaExponent F n (QuotientGroup.mk g : GL (Fin n) F ⧸ integralGL F n).out =
      iwasawaExponent F n g := by sorry
