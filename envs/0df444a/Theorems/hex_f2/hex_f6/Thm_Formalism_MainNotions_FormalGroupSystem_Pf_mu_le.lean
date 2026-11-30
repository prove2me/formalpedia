-- Prove2me | Theorems.hex_f2.hex_f6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mu_le
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.mu_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:24:34.34146+00:00
-- url     : https://prove2.me/theorems/f2f621c2-26e3-56a8-941c-8111edcf3567
-- title:
--   Pf: mu le
-- statement:
--   The Pf construction uses the mu le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L470-L483
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L470-L483

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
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
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.mu_le (h : Std p n' k1 t m c r TT a b lam0 w) {j l i : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ j) (h3 : j ≤ m)
    (hi : i ≤ t) :
    muZ t w j ≤ (∑ s ∈ univ.filter (fun s : Fin n' => ¬ IsOddPos s), w l s -
      ∑ s ∈ univ.filter (fun s : Fin n' => IsOddPos s), w l s) + ((n' / 2 : ℕ) : ℤ) * ((t : ℤ) - 2 * i) := by sorry
