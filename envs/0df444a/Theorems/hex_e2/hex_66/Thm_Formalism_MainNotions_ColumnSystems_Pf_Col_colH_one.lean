-- Prove2me | Theorems.hex_e2.hex_66.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_colH_one
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Col.colH_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:22:55.192035+00:00
-- url     : https://prove2.me/theorems/e2662a70-744d-5674-84cd-5c74fa81b6b6
-- title:
--   Col: col H one
-- statement:
--   The Col construction uses the col H one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SymbolEq.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SymbolEq.lean#L15-L19

import Definitions.hex_b9.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NotCostlyZero
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_41.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SymbolEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.Col
variable {N K : ℕ} {vecc : Fin N → Bool} {B : Fin N → ℕ} {ka : Fin (N + 1) → Fin K → ℤ} {nu : ℕ → ℤ}

theorem Formalism.MainNotions.ColumnSystems.Pf.Col.colH_one (a c : ℤ) : colH (fun _ : Fin 1 => a) c = if c ≤ a then 1 else 0 := by sorry
