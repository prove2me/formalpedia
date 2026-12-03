-- Prove2me | Theorems.hex_ec.hex_8a.Thm_Formalism_L2_G_Pend_aw_eq_iff
-- name    : Formalism.L2.G.Pend.aw_eq_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:42:28.004433+00:00
-- url     : https://prove2.me/theorems/ec8aa2e7-6cfb-43a6-8ff8-dc4bde65043e
-- title:
--   Pend: aw eq iff
-- statement:
--   The Pend construction uses the aw eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WeightUpdateAtPlace.lean#L264-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WeightUpdateAtPlace.lean#L264-L270

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0b.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkLatTupUpdate
import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.L2.G.Pend.aw_eq_iff (v : X.Pl) (j : ℕ) (La Ma : X.Lt j) (La' Ma' : X.Lt (j + 1)) :
    aw X v j La La' = aw X v j Ma Ma' ↔
      (La.1 = Ma.1 ∧ ∀ u, u ≠ X.vJ j v → La.2 u = Ma.2 u) ∧
        (La'.1 = Ma'.1 ∧ ∀ u, u ≠ X.vJ (j + 1) v → La'.2 u = Ma'.2 u) := by sorry
