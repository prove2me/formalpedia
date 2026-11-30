-- Prove2me | Theorems.hex_ef.hex_6e.Thm_Formalism_MainNotions_G_LatticeSystems_nt_smul_update
-- name    : Formalism.MainNotions.G.LatticeSystems.nt_smul_update
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:36:18.731934+00:00
-- url     : https://prove2.me/theorems/ef6e11b2-d356-54a4-bea9-c40c8fb68f84
-- title:
--   Lattice Systems: nt smul update
-- statement:
--   The Lattice Systems construction uses the nt smul update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1159-L1179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1159-L1179

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.nt_smul_update (G : GAtP p) (i : G.comp) (γ : (G.lev i).Γ) (v : Fin G.P.nV) (L : G.P.Tup)
    (A : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v)) :
    (G.lev i).smul γ
      (Function.update (β := fun v => Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v)) L v A) =
    Function.update (β := fun v => Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v)) ((G.lev i).smul γ L) v
      (A.map (nt_phi (G.P.W v) ((G.lev i).act v γ))) := by sorry
