-- Prove2me | Theorems.hex_e2.hex_95.Thm_Nikodym_MultiQuad_abs_emb_mono_le
-- name    : Nikodym.MultiQuad.abs_emb_mono_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:11:13.309946+00:00
-- url     : https://prove2.me/theorems/e2958d98-31dd-5189-8111-ee55d9f0bad0
-- title:
--   Multi Quad: abs emb mono le
-- statement:
--   Blueprint K03: `|σ_ε(mono T)| ≤ ∏ j, r j`; this is the constant `K₀` of the scaffold.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L200-L204
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L200-L204

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Theorems.hex_30.hex_1e.Thm_Nikodym_MultiQuad_Admissible_mono

set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.abs_emb_mono_le (hr1 : ∀ j, 1 < r j) (ε : Fin m → ℤˣ) (T : Finset (Fin m)) :
    |emb r ε (mono r T)| ≤ ∏ j, (r j : ℝ) := by sorry
