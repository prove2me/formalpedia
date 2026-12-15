-- Prove2me | Theorems.hex_f1.hex_0d.Thm_HadamardTransform_hadamardN_conjTranspose_mul_self
-- name    : HadamardTransform.hadamardN_conjTranspose_mul_self
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:43:59.464298+00:00
-- url     : https://prove2.me/theorems/f10d4b80-fcd6-5029-b623-8ae37be2b2e0
-- title:
--   The n-fold Hadamard transform is unitary
-- statement:
--   **The $n$-fold Hadamard transform is unitary.**
--
--   $$\left(H^{\otimes n}\right)^{\dagger} H^{\otimes n} = I.$$
--
--   This is the form in which the transform is used as a change of basis: it is what guarantees that
--   conjugating a state by $H^{\otimes n}$ — the standard way of expressing an $X$-basis measurement as
--   a computational-basis measurement — again yields a state, with the outcome probabilities of the
--   rotated basis.
-- source:
--   Derived statements, proved here. Basic properties of the n-fold Hadamard transform of the definitions library, for which no theorems existed: character orthogonality on the Boolean cube, and that the transform is an involution, Hermitian and unitary. Needed wherever an X-basis measurement is expressed as a computational-basis measurement of the Hadamard-conjugated state, as in de Wolf p.26 (2.1) and Childs p.133 (26.2).

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates

open QAlgorithms

open scoped Matrix

namespace HadamardTransform

theorem hadamardN_conjTranspose_mul_self (n : ℕ) : (hadamardN n)ᴴ * hadamardN n = 1 := by sorry

end HadamardTransform
