-- Prove2me | Theorems.hex_f1.hex_98.Thm_Formalism_L2_SG_Saturated_mapL_mul
-- name    : Formalism.L2.SG.Saturated.mapL_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:43:55.447167+00:00
-- url     : https://prove2.me/theorems/f19836b5-f97f-53f7-8e97-b0b1ee77e170
-- title:
--   Saturated: map L mul
-- statement:
--   The Saturated construction uses the map L mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L66-L68

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem Formalism.L2.SG.Saturated.mapL_mul (β γ : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    {T : E} (F : LFlag S r T) :
    mapL (β * γ) (Subgroup.mul_mem _ hβ hγ) F = mapL β hβ (mapL γ hγ F) := by sorry
