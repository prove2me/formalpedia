-- Prove2me | Theorems.hex_e4.hex_10.Thm_UpperTheory_orbitalSideBaseField_of_absoluteConvergence
-- name    : UpperTheory.orbitalSideBaseField_of_absoluteConvergence
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:03:51.097478+00:00
-- url     : https://prove2.me/theorems/e410d45c-a525-5cb3-9f9a-375397af3cc4
-- title:
--   Upper Theory: orbital Side Base Field of absolute Convergence
-- statement:
--   The Upper Theory construction uses the orbital Side Base Field of absolute Convergence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/OrbitalSideBaseFieldOfAbsoluteConvergence.lean#L5-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/OrbitalSideBaseFieldOfAbsoluteConvergence.lean#L5-L82

import Definitions.hex_5b.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SelmerRankBoundLaurent
import Definitions.hex_9c.hex_b2.Def_Development_AutomorphicArithmetic_AdelicQuotients_OrbitalSideBaseFieldOfAbsoluteConvergence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4
open MeasureTheory NumberField IsDedekindDomain Topology Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction

theorem UpperTheory.orbitalSideBaseField_of_absoluteConvergence :
    SideAbs → RPF → RPCen → UniLoc → UniOf → TComm → SepLoc → CentLoc → InfF → SideF := by sorry
