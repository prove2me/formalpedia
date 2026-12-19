-- Prove2me | Theorems.hex_de.hex_cb.Thm_UpperTheory_Gal_InertialTypesAlt_G_locTw
-- name    : UpperTheory.Gal.InertialTypesAlt.G.locTw
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T03:20:55.422503+00:00
-- url     : https://prove2.me/theorems/decb4c90-5701-59c3-a709-c1cdd4c7df5c
-- title:
--   G: loc Tw
-- statement:
--   The G construction uses the loc Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/PowerMatchingTraces/LocTw.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/PowerMatchingTraces/LocTw.lean#L13-L21

import Definitions.hex_c2.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_MatchPowAlt
import Definitions.hex_8f.hex_f5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocFlath
import Definitions.hex_db.hex_e6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_IsLocCompTwistFills
import Definitions.hex_3b.hex_a5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_LocTw
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_72.hex_67.Thm_Formalism_FourierDecayAlt_P_S6x2_locTw
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.L1 Formalism.BasicNotions GlobalTheory.PRep GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
open Formalism.L2.Host UpperTheory.V.Published UpperTheory.CBC
open scoped Classical
open UpperTheory.Gal.InertialTypesAlt.G

theorem UpperTheory.Gal.InertialTypesAlt.G.locTw :
    UpperTheory.Gal.InertialTypesAlt.G.LocTw := by sorry
