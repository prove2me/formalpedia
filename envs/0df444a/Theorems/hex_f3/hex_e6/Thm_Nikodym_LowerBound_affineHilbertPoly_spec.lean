-- Prove2me | Theorems.hex_f3.hex_e6.Thm_Nikodym_LowerBound_affineHilbertPoly_spec
-- name    : Nikodym.LowerBound.affineHilbertPoly_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:00:47.573075+00:00
-- url     : https://prove2.me/theorems/f3e647df-5afe-5266-8976-a8ebeeb053ef
-- title:
--   Lower Bound: affine Hilbert Poly spec
-- statement:
--   Blueprint A03: if the Hilbert function is eventually polynomial, `affineHilbertPoly I` is
--   that polynomial.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L219-L222
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L219-L222

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.affineHilbertPoly_spec (I : Ideal (MvPolynomial (Fin d) K))
    (h : ∃ p : Polynomial ℚ, ∀ᶠ t : ℕ in atTop, (hilbert I t : ℚ) = p.eval (t : ℚ)) :
    ∀ᶠ t : ℕ in atTop, (hilbert I t : ℚ) = (affineHilbertPoly I).eval (t : ℚ) := by sorry
