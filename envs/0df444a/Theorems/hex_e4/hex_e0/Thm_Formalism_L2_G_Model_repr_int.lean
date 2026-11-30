-- Prove2me | Theorems.hex_e4.hex_e0.Thm_Formalism_L2_G_Model_repr_int
-- name    : Formalism.L2.G.Model.repr_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:30:50.056322+00:00
-- url     : https://prove2.me/theorems/e4e04b94-345b-527b-9a50-c134b3f2b3a5
-- title:
--   Model: repr int
-- statement:
--   The Model construction uses the repr int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideLat.lean#L42-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideLat.lean#L42-L61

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

theorem Formalism.L2.G.Model.repr_int {O Kf V : Type} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V] [Module Kf V]
    [Module O V] [IsScalarTower O Kf V] {I : Type} (Z : Module.Basis I Kf V) (P : V)
    (hP : P ∈ Submodule.span O (Set.range Z)) (j : I) : Z.repr P j ∈ Set.range (algebraMap O Kf) := by sorry
