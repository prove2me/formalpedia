-- Prove2me | Theorems.hex_f8.hex_b6.Thm_Formalism_L2_JointsSAlt_idem
-- name    : Formalism.L2.JointsSAlt.idem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:19:42.027788+00:00
-- url     : https://prove2.me/theorems/f8b6b92e-c750-5ce1-9ef3-be19576796f6
-- title:
--   Joints SAlt: idem
-- statement:
--   The Joints SAlt construction uses the idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/JointsTiedS.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/JointsTiedS.lean#L38-L39

import Definitions.hex_23.hex_27.Def_Formalism_LocalToGlobal_RatioJoints_CharacterProductEqOne
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_28.hex_31.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LinkedFamiliesFixedValues
import Definitions.hex_d7.hex_ae.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RingSpecNormalisedCharacterEqAlt
import Definitions.hex_13.hex_0b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_JointsTiedS
import Theorems.hex_f8.hex_c1.Thm_Formalism_L2_JointsS_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2
open Formalism.L2.Joints
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC}
open Formalism.L2.JointsS
variable {ex : Extra D L hT Gi Gl K Y cX} {T : _root_.Formalism.L2.TiedDataSAlt ex}

theorem Formalism.L2.JointsSAlt.idem (_ : _root_.Formalism.L2.JointsSAlt T) (P : HeightOneSpectrum (𝓞 D.host.E)) : ∃ e, Formalism.L2.JoinChr.IsPlIdem D e P := by sorry
