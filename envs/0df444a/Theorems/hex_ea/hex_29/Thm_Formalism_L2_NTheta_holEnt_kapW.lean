-- Prove2me | Theorems.hex_ea.hex_29.Thm_Formalism_L2_NTheta_holEnt_kapW
-- name    : Formalism.L2.NTheta.holEnt_kapW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:22:11.485604+00:00
-- url     : https://prove2.me/theorems/ea29aeda-2e5a-52ab-b4a9-02e2980f22de
-- title:
--   NTheta: hol Ent kap W
-- statement:
--   The NTheta construction uses the hol Ent kap W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HeckeThetaElements/DefsWt.lean#L133-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HeckeThetaElements/DefsWt.lean#L133-L145

import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism Formalism.L2 Formalism.L2.NTheta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.NTheta.holEnt_kapW {R : Ranks} (h : HCParam R) (p q : ℕ) (hpq : Odd (p + q)) (a : Fin p ⊕ Fin q) :
    holEnt p q (kapW h p q) a = Sum.elim (fun i : Fin p => lamAt h i) (fun c : Fin q => lamAt h (p + c)) a := by sorry
