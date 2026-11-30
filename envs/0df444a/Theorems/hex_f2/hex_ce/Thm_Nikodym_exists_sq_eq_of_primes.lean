-- Prove2me | Theorems.hex_f2.hex_ce.Thm_Nikodym_exists_sq_eq_of_primes
-- name    : Nikodym.exists_sq_eq_of_primes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:28:08.51776+00:00
-- url     : https://prove2.me/theorems/f2cebc87-4d4c-555f-98ce-54d87cb44771
-- title:
--   Nikodym: exists sq eq of primes
-- statement:
--   Blueprint M02 (Legendre step, from L01): for `F` of odd prime cardinality and distinct primes
--   `ℓ, ℓ' < |F|`, there is a squarefree `r > 1` dividing `ℓ ℓ'` which is a square in `F`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Main.lean#L44-L54
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Main.lean#L44-L54

import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith
import Definitions.hex_2e.hex_26.Def_Nikodym_MultiQuadratic_Scaffold
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_bd.hex_c1.Def_Nikodym_Construction_Main
set_option autoImplicit true
open Nikodym
open Real

theorem Nikodym.exists_sq_eq_of_primes {F : Type*} [Field F] [Fintype F] (hp : (Fintype.card F).Prime)
    (hodd : Odd (Fintype.card F)) {ℓ ℓ' : ℕ} (hℓ : ℓ.Prime) (hℓ' : ℓ'.Prime) (hne : ℓ ≠ ℓ')
    (h1 : ℓ < Fintype.card F) (h2 : ℓ' < Fintype.card F) :
    ∃ (r : ℕ) (s : F), s ^ 2 = (r : F) ∧ 1 < r ∧ Squarefree r ∧ r ∣ ℓ * ℓ' := by sorry
