-- Prove2me | Theorems.hex_e5.hex_11.Thm_WeylAlgebra_rep_injective
-- name    : WeylAlgebra.rep_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:12:28.692817+00:00
-- url     : https://prove2.me/theorems/e5116b96-853a-5d17-ae98-e25950379082
-- title:
--   Weyl Algebra: rep injective
-- statement:
--   Over a domain of characteristic zero the polynomial representation is faithful.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L197-L200
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L197-L200

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}
variable [IsDomain R] [CharZero R]

theorem WeylAlgebra.rep_injective : Function.Injective (rep R σ) := by sorry
