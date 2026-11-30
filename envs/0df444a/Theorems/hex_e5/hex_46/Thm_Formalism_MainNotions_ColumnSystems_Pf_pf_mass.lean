-- Prove2me | Theorems.hex_e5.hex_46.Thm_Formalism_MainNotions_ColumnSystems_Pf_pf_mass
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pf_mass
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:12:29.600276+00:00
-- url     : https://prove2.me/theorems/e5460c0f-2fbb-5572-8276-ae05eecefaf7
-- title:
--   Pf: pf mass
-- statement:
--   The Pf construction uses the pf mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairFacts.lean#L37-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairFacts.lean#L37-L60

import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
import Definitions.hex_c7.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount
import Definitions.hex_fe.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_UpperCountOfTopRows
import Definitions.hex_35.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
variable {s r : ℕ} {A : ℕ} {Ai Ci : Fin s → ℕ} {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} {lam : Fin r → ℤ}

theorem Formalism.MainNotions.ColumnSystems.Pf.pf_mass (h : IsChain (kLetters A Ai Ci) mu) : ∀ (n : ℕ) (hn : n ≤ s),
    pfMass (fun t : Fin r => mu ⟨2 * n + 1, by omega⟩ t.succ) ≤ ∑ x : Fin s, if x.val < n then (Ci x : ℤ) else 0 := by sorry
