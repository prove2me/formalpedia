-- Prove2me | Theorems.hex_f7.hex_2e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_countG
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.countG
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:21:55.577787+00:00
-- url     : https://prove2.me/theorems/f72e4060-5add-5014-b1b4-8598b32b3c97
-- title:
--   Pf: count G
-- statement:
--   The Pf construction uses the count G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LatAtZeroUpd.lean#L29-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LatAtZeroUpd.lean#L29-L71

import Definitions.hex_0b.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkLatTupUpdate
import Definitions.hex_dc.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LatAtZeroUpd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset Formalism.MainNotions.G.LatticeSystems
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.countG (hC : CountLoc) (v : X.Pl) (j i : ℕ) (L : (X.Pj j).Tup) (L' : (X.Pj (j + 1)).Tup)
    (hL : (X.Pj j).IsLatTup L) (hL' : (X.Pj (j + 1)).IsLatTup L') :
    ∑ L1 ∈ EE (X.Pj (j + 1)) (X.vJ (j + 1) v) i (L' (X.vJ (j + 1) v)),
        X.ind v j L (Function.update L' (X.vJ (j + 1) v) L1) =
      ∑ l ∈ range (i + 1), nC X v i l •
        ∑ A1 ∈ UP (X.Pj j) (X.vJ j v) (i - l) (L (X.vJ j v)), X.ind v j (Function.update L (X.vJ j v) A1) L' := by sorry
