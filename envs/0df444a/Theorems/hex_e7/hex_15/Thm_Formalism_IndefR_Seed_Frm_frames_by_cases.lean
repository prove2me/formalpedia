-- Prove2me | Theorems.hex_e7.hex_15.Thm_Formalism_IndefR_Seed_Frm_frames_by_cases
-- name    : Formalism.IndefR.Seed.Frm.frames_by_cases
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:44:57.113311+00:00
-- url     : https://prove2.me/theorems/e715be2d-5769-550c-b7b8-4b9c7d7bb69f
-- title:
--   Frm: frames by cases
-- statement:
--   The Frm construction uses the frames by cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FrmCase.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FrmCase.lean#L16-L28

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_71.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_SelfDualFramesExistOfDiagonal
import Definitions.hex_48.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FrmCase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.Frm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Links Formalism.IndefR.Lev
variable {D : D7}

theorem Formalism.IndefR.Seed.Frm.frames_by_cases {T : Type} (hSD : FrmP.SDFramesExist D) (Pg Sd : Finset (Pl D.host.E)) (Q : T → Finset (Pl D.host.E)) :
    ∃ (ΛY : ∀ j, Submodule (𝓞 D.host.E) (Fin (Yc D j).rank → D.host.E))
      (ΛX : Submodule (𝓞 D.host.E) (Fin D.sp.X'.rank → D.host.E))
      (ΛV : ∀ i, Submodule (𝓞 D.host.E) (Fin (Vc D i).rank → D.host.E))
      (ΛW : ∀ i, Submodule (𝓞 D.host.E) (Fin (Wc D i).rank → D.host.E))
      (βY : ∀ j, GL (Fin (Yc D j).rank) (EAf D)) (βX : GL (Fin D.sp.X'.rank) (EAf D))
      (βV : ∀ i, GL (Fin (Vc D i).rank) (EAf D)) (βW : ∀ i, GL (Fin (Wc D i).rank) (EAf D)),
      SDFrames ΛY ΛX ΛV ΛW βY βX βV βW ∧ (FramesExist D Pg Sd Q → NormalClauses Pg Sd Q βY βW) := by sorry
