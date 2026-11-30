-- Prove2me | Theorems.hex_eb.hex_7a.Thm_Formalism_L2_G_sigmaOf_pow
-- name    : Formalism.L2.G.sigmaOf_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:42:05.906853+00:00
-- url     : https://prove2.me/theorems/eb7afa67-3fcc-5713-914e-1fb45e9d526d
-- title:
--   G: sigma Of pow
-- statement:
--   The G construction uses the sigma Of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/PosCompatOfBase.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/PosCompatOfBase.lean#L17-L19

import Definitions.hex_09.hex_62.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_LevelGatherings
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_bb.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_PosCompatOfBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.UG Formalism.MainNotions.G Formalism.FrobeniusOrbits
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.G.sigmaOf_pow {R : Ranks} (H : Host R) (g : R.GG) (s : ℕ) (x : H.E) :
    H.sigmaOf (g ^ s) x = ((H.sigmaOf g) ^ s) x := by sorry
