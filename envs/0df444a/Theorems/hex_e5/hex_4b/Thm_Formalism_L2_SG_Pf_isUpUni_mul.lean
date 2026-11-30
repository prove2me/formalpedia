-- Prove2me | Theorems.hex_e5.hex_4b.Thm_Formalism_L2_SG_Pf_isUpUni_mul
-- name    : Formalism.L2.SG.Pf.isUpUni_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:05:50.740269+00:00
-- url     : https://prove2.me/theorems/e54b9816-aacb-4e1a-8cce-a595f2b9d49e
-- title:
--   Pf: is Up Uni mul
-- statement:
--   The Pf construction uses the is Up Uni mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TermDefPf.lean#L431-L450
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TermDefPf.lean#L431-L450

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

theorem Formalism.L2.SG.Pf.isUpUni_mul {N : ℕ} {U V : Matrix (Fin N) (Fin N) E} (hU : IsUpUni U) (hV : IsUpUni V) :
    IsUpUni (U * V) := by sorry
