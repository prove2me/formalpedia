-- Prove2me | Theorems.hex_dd.hex_23.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_up_card
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.up_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:25:03.854707+00:00
-- url     : https://prove2.me/theorems/dd231246-604b-5b2b-8816-8ff6d4f7f624
-- title:
--   Cnt: up card
-- statement:
--   The Cnt construction uses the up card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SmulPsiGUp.lean#L114-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SmulPsiGUp.lean#L114-L145

import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
import Definitions.hex_48.hex_29.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TypeIIDown
import Definitions.hex_8d.hex_23.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulPsiGUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
  [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.up_card (p n' k : ℕ) (h : Res (p : W) F) (hq : Nat.card F = p ^ n') (hq1 : 2 ≤ p ^ n')
    (g : Matrix (Fin n) (Fin n) Qq) (hg : IsUnit g.det) (Pd : Submodule W (Fin n → Qq) → Prop)
    (Pu : Submodule F (Fin n → F) → Prop) (hP : ∀ U, Pd (LatOf (W := W) (gUp p g) U) ↔ Pu U) :
    Nat.card {A1 : Submodule W (Fin n → Qq) // IsEdge p n' k ⟨colSpan W g, A1⟩ ∧ Pd A1} =
      Nat.card {U : Submodule F (Fin n → F) // Pu U ∧ Module.finrank F U = k} := by sorry
