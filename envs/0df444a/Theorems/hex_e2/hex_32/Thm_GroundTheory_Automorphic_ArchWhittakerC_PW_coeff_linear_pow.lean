-- Prove2me | Theorems.hex_e2.hex_32.Thm_GroundTheory_Automorphic_ArchWhittakerC_PW_coeff_linear_pow
-- name    : GroundTheory.Automorphic.ArchWhittakerC.PW.coeff_linear_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:42:56.079052+00:00
-- url     : https://prove2.me/theorems/e232b740-87e4-5198-877b-d70e794c940d
-- title:
--   PW: coeff linear pow
-- statement:
--   The PW construction uses the coeff linear pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L178-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L178-L193

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Definitions.hex_44.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqZeroOfForallIntegralCoeff
import Definitions.hex_6b.hex_31.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_PeterWeyl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.PW
open Matrix MeasureTheory Complex Finset Polynomial
variable (g : U2 → ℂ)
variable {g}

theorem GroundTheory.Automorphic.ArchWhittakerC.PW.coeff_linear_pow (a b : ℂ) (m i : ℕ) :
    ((C a * X + C b) ^ m).coeff i = (m.choose i : ℂ) * a ^ i * b ^ (m - i) := by sorry
