-- Prove2me | Theorems.hex_f3.hex_9a.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_hT_span_left
-- name    : Formalism.L2.SG.Pf.RelativeIndexFlags.hT_span_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:50:34.797556+00:00
-- url     : https://prove2.me/theorems/f39a86cb-5709-5f43-aca5-9667ac01e406
-- title:
--   Relative Index Flags: h T span left
-- statement:
--   The Relative Index Flags construction uses the h T span left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/HTSpanLeft.lean#L95-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/HTSpanLeft.lean#L95-L104

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_dd.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_HTSpanLeft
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)
variable {Λ}
variable {r : ℕ}

theorem Formalism.L2.SG.Pf.RelativeIndexFlags.hT_span_left {ι : Type*} (v : ι → S.V) (y : S.V) (hv : ∀ a, S.hT (v a) y = 0) :
    ∀ x ∈ Submodule.span E (Set.range v), S.hT x y = 0 := by sorry
