-- Prove2me | Theorems.hex_ea.hex_2b.Thm_Formalism_L2_SG_Pf_sum_castLE_td
-- name    : Formalism.L2.SG.Pf.sum_castLE_td
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:57:34.504182+00:00
-- url     : https://prove2.me/theorems/ea2bfa17-c7e6-5c65-a172-71b5849d8303
-- title:
--   Pf: sum cast LE td
-- statement:
--   The Pf construction uses the sum cast LE td property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TermDefPf.lean#L354-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TermDefPf.lean#L354-L360

import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T)
variable (P : LFlag S r T' → Prop)
variable {Λ : Submodule (𝓞 E) S.V}

theorem Formalism.L2.SG.Pf.sum_castLE_td {N l : ℕ} (h : l ≤ N) (g : Fin N → E) (hg : ∀ d : Fin N, l ≤ d.1 → g d = 0) :
    ∑ d, g d = ∑ d' : Fin l, g (Fin.castLE h d') := by sorry
