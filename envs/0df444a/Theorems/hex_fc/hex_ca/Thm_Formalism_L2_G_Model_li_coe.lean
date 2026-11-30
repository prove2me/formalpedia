-- Prove2me | Theorems.hex_fc.hex_ca.Thm_Formalism_L2_G_Model_li_coe
-- name    : Formalism.L2.G.Model.li_coe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:30:53.708231+00:00
-- url     : https://prove2.me/theorems/fcca8349-c657-5de1-92fc-799f3e538b56
-- title:
--   Model: li coe
-- statement:
--   The Model construction uses the li coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideLat.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideLat.lean#L63-L71

import Definitions.hex_3b.hex_8a.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideTen
import Definitions.hex_bf.hex_c3.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideLat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems

theorem Formalism.L2.G.Model.li_coe {O Kf X : Type} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup X] [Module Kf X]
    [Module O X] [IsScalarTower O Kf X] (hinj : Function.Injective (algebraMap O Kf)) {I : Type}
    (Vs : Submodule Kf X) (Z : Module.Basis I Kf Vs) : LinearIndependent O (fun i => ((Z i : Vs) : X)) := by sorry
