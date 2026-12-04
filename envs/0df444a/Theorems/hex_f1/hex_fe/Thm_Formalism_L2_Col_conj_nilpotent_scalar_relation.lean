-- Prove2me | Theorems.hex_f1.hex_fe.Thm_Formalism_L2_Col_conj_nilpotent_scalar_relation
-- name    : Formalism.L2.Col.conj_nilpotent_scalar_relation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:54:18.718149+00:00
-- url     : https://prove2.me/theorems/f1fe4415-70d0-5939-adda-20dfe1feba46
-- title:
--   Col: conj nilpotent scalar relation
-- statement:
--   The Col construction uses the conj nilpotent scalar relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L153-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L153-L202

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

theorem Formalism.L2.Col.conj_nilpotent_scalar_relation {r : ℕ} {bl : List ℕ} (c : Fin n → κ) (s : Equiv.Perm (Fin n)) (u : Fin n → κ)
    (hco : ∀ b : Fin n, coarse r bl (s b).val = coarse r bl b.val) (M : Matrix (Fin n) (Fin n) κ)
    (hM : ∀ a b, M a b = if a = s b then u b else 0) (h : GL (Fin n) κ) (hh : h ∈ blockUT n κ r bl)
    (e : (v0A κ r c).1 * h.1 = M * (v0A κ r c).1) (a i : Fin n) (ha : r ≤ a.val) (hi : i.val < r) :
    c (s i) * u i = u (s⁻¹ a) * c i := by sorry
