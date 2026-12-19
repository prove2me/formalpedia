-- Prove2me | Theorems.hex_e1.hex_ee.Thm_UpperTheory_ConvolutionTheory_Sph_powSat
-- name    : UpperTheory.ConvolutionTheory.Sph.powSat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:54:13.21852+00:00
-- url     : https://prove2.me/theorems/e1ee2fd7-8dd4-578a-9faf-148a29f939bc
-- title:
--   Sph: pow Sat
-- statement:
--   The Sph construction uses the pow Sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalIdeles/PowSat.lean#L36-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalIdeles/PowSat.lean#L36-L47

import Mathlib
import Definitions.hex_7e.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_SphConj
import Definitions.hex_09.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_PowTwist
import Definitions.hex_a9.hex_30.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_PowSat
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.C GlobalTheory.CuspRep Formalism.L2.Host Formalism.ConjugateSelfDual UpperTheory.V.Published UpperTheory.CBC
open UpperTheory.ConvolutionTheory.Sph.PW

theorem UpperTheory.ConvolutionTheory.Sph.powSat :
    UpperTheory.ConvolutionTheory.Sph.PowSat := by sorry
