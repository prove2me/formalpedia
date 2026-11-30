-- Prove2me | Theorems.hex_ea.hex_2f.Thm_Formalism_L2_NTheta_kapW_cast
-- name    : Formalism.L2.NTheta.kapW_cast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:22:07.511282+00:00
-- url     : https://prove2.me/theorems/ea2f0b46-d1e0-53b7-aca5-b099329bf678
-- title:
--   NTheta: kap W cast
-- statement:
--   The NTheta construction uses the kap W cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HeckeThetaElements/DefsWt.lean#L127-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HeckeThetaElements/DefsWt.lean#L127-L131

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

theorem Formalism.L2.NTheta.kapW_cast {R : Ranks} (h : HCParam R) (p q : ℕ) (hpq : Odd (p + q)) (a : Fin p ⊕ Fin q) :
    ((kapW h p q a : ℤ) : ℚ) = kapQ h p q a := by sorry
