-- Prove2me | Theorems.hex_93.hex_f8.Thm_Matrix_coeffs_sup_one
-- name    : Matrix.coeffs_sup_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T09:53:34.351932+00:00
-- url     : https://prove2.me/theorems/93f8d0e2-7183-4a0f-bbc0-dc22ca431a55
-- title:
--   Matrix: coeffs sup one
-- statement:
--   The Matrix construction uses the coeffs sup one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/chrisflav/bruhat-tits/blob/1d61dd553feb2d1ed35c249298304b818765779c/BruhatTits/Utils/Matrix.lean#L281-L291
-- source:
--   https://github.com/chrisflav/bruhat-tits/blob/1d61dd553feb2d1ed35c249298304b818765779c/BruhatTits/Utils/Matrix.lean#L281-L291

import Definitions.hex_e0.hex_8c.Def_BruhatTits_Utils_RingHom
import Definitions.hex_4a.hex_c2.Def_BruhatTits_Utils_Subring
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_6b.hex_41.Def_BruhatTits_Utils_Matrix
set_option autoImplicit false
open BigOperators
open Matrix
variable {R : Type*}
variable {n m n' m' : Type*}
variable [CommRing R]
variable {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀)
variable [DecidableEq m] [Fintype n] [Fintype m]
variable [Fintype n'] [Nonempty n'] [Fintype m'] [Nonempty m']
variable [DecidableEq n'] [DecidableEq m']
variable [Nonempty n] [Nonempty m]

theorem Matrix.coeffs_sup_one [DecidableEq n] : (1 : Matrix n n R).coeffs_sup v = 1 := by sorry
