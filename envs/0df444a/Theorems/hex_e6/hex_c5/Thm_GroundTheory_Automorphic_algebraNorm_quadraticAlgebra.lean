-- Prove2me | Theorems.hex_e6.hex_c5.Thm_GroundTheory_Automorphic_algebraNorm_quadraticAlgebra
-- name    : GroundTheory.Automorphic.algebraNorm_quadraticAlgebra
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:37:25.328731+00:00
-- url     : https://prove2.me/theorems/e6c51e4d-1de6-5220-8bb7-8216b2143888
-- title:
--   Automorphic: algebra Norm quadratic Algebra
-- statement:
--   The Automorphic construction uses the algebra Norm quadratic Algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianNormLocal.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianNormLocal.lean#L12-L18

import Mathlib
import Definitions.hex_8c.hex_82.Def_GroundTheory_GlobalFields_HasseNorm
import Definitions.hex_4c.hex_9d.Def_GroundTheory_AutomorphicForms_HermitianNormLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Module TensorProduct
variable {R : Type*} [CommRing R]

theorem GroundTheory.Automorphic.algebraNorm_quadraticAlgebra (a : R) (z : QuadraticAlgebra R a 0) :
    Algebra.norm R z = z.re ^ 2 - a * z.im ^ 2 := by sorry
