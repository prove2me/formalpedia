-- Prove2me | Theorems.hex_f3.hex_c9.Thm_Formalism_L2_NTheta_kapQ_int
-- name    : Formalism.L2.NTheta.kapQ_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:26:24.996603+00:00
-- url     : https://prove2.me/theorems/f3c9d9fa-a01d-49e7-873a-22244e11797f
-- title:
--   NTheta: kap Q int
-- statement:
--   The NTheta construction uses the kap Q int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HeckeThetaElements/DefsWt.lean#L107-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HeckeThetaElements/DefsWt.lean#L107-L125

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

theorem Formalism.L2.NTheta.kapQ_int {R : Ranks} (h : HCParam R) (p q : ℕ) (hpq : Odd (p + q)) (a : Fin p ⊕ Fin q) :
    ∃ z : ℤ, kapQ h p q a = z := by sorry
