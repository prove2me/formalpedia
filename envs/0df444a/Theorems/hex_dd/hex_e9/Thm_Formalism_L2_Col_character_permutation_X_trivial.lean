-- Prove2me | Theorems.hex_dd.hex_e9.Thm_Formalism_L2_Col_character_permutation_X_trivial
-- name    : Formalism.L2.Col.character_permutation_X_trivial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:52:03.728572+00:00
-- url     : https://prove2.me/theorems/dde9ae3e-c702-5e14-a466-37f37239fc1d
-- title:
--   Col: character permutation X trivial
-- statement:
--   The Col construction uses the character permutation X trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L827-L848
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L827-L848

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
open Classical

theorem Formalism.L2.Col.character_permutation_X_trivial (hPr : Pr.Ok) (hCh : Ch.Ok) (hξ : XiSign Pr sel (mu : Chr X.F X.E X.K)) (s : Equiv.Perm (Fin (R.N R.m - 1)))
    (hfix : ∀ b : Fin (R.N R.m - 1), b.val < R.r → s b = b)
    (hco : ∀ b : Fin (R.N R.m - 1), coarse R.r (List.replicate R.m R.t) (s b).val = coarse R.r (List.replicate R.m R.t) b.val)
    (h : ↥(rowTyKK Ch sel mu).inv.grp) (hh : ∀ w, h.1 w = permGL _ s) : (rowTyKK Ch sel mu).inv.chr h = 1 := by sorry
