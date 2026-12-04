-- Prove2me | Theorems.hex_f9.hex_8c.Thm_Formalism_L2_Col_permutation_commutes_nilpotent
-- name    : Formalism.L2.Col.permutation_commutes_nilpotent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:53:35.136173+00:00
-- url     : https://prove2.me/theorems/f98c763e-699c-53e9-aef9-8f3bb68b58a1
-- title:
--   Col: permutation commutes nilpotent
-- statement:
--   The Col construction uses the permutation commutes nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L204-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L204-L223

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable (κ : Type) [CommRing κ] {n : ℕ}
variable {κ}

theorem Formalism.L2.Col.permutation_commutes_nilpotent {r : ℕ} (c : Fin n → κ) (s : Equiv.Perm (Fin n)) (hfix : ∀ b : Fin n, b.val < r → s b = b) (x : κ) :
    (x • pM κ s) * (v0A κ r c).1 = (v0A κ r c).1 * (x • pM κ s) := by sorry
