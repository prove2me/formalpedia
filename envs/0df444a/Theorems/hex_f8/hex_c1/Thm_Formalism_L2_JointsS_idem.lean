-- Prove2me | Theorems.hex_f8.hex_c1.Thm_Formalism_L2_JointsS_idem
-- name    : Formalism.L2.JointsS.idem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:44:06.995893+00:00
-- url     : https://prove2.me/theorems/f8c18898-ae31-5f05-b0b2-ae33e4ed9f0f
-- title:
--   Joints S: idem
-- statement:
--   The Joints S construction uses the idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/RatioJoints/CharacterProductEqOne.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/RatioJoints/CharacterProductEqOne.lean#L49-L50

import Definitions.hex_a2.hex_86.Def_Formalism_LocalToGlobal_ClassS
import Definitions.hex_26.hex_b4.Def_Formalism_LocalToGlobal_RatioJoints_IsRatioAt
import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_c0.hex_85.Def_Formalism_LocalToGlobal_JointCharacters_SameChr
import Definitions.hex_23.hex_27.Def_Formalism_LocalToGlobal_RatioJoints_CharacterProductEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2
open Formalism.L2.Joints
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC}
open Formalism.L2.JointsS
variable {ex : Extra D L hT Gi Gl K Y cX} {T : LinkedFamilyData ex}

theorem Formalism.L2.JointsS.idem (_ : JointsS T) (P : HeightOneSpectrum (𝓞 D.host.E)) : ∃ e, Formalism.L2.JoinChr.IsPlIdem D e P := by sorry
