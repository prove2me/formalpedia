-- Prove2me | Theorems.hex_f5.hex_27.Thm_HodgeComputer_QuadricContactResidual_normalDerivative_relPrime
-- name    : HodgeComputer.QuadricContactResidual.normalDerivative_relPrime
-- status  : Proved
-- author  : @shivm
-- created : 2026-11-07T03:44:03.006703+00:00
-- url     : https://prove2.me/theorems/f527bb90-cb80-4294-930f-59ef6da74ef6
-- title:
--   Quadric contact residual: the first normal derivative is a legal denominator
-- statement:
--   For exactly the sextic $F$ of the quadric-contact-residual instance, its first partial derivative is relatively prime to $F$:
--
--   $$\operatorname{IsRelPrime}_{\mathbb C[X_0,X_1,X_2,Y_0,Y_1,Y_2]}\left(F,\frac{\partial F}{\partial X_0}\right).$$
--
--   Every common polynomial divisor is therefore a unit. This is the denominator-admissibility condition for the normal-chart certificate construction. The assertion concerns polynomial relative primality, not comaximality.
-- source:
--   https://github.com/hodge-computer/sextics/blob/83fbf5c9a0afe9136ce4f1ed324d085a2c899bd0/data/quadric-contact-residual/instance.rec; derived exact coprimality consequence, proved by line specialization.

import Definitions.hex_24.hex_83.Def_HodgeComputerQuadricContactResidual
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart

set_option autoImplicit false
open HodgeComputer HodgeComputer.QuadricContactResidual

theorem HodgeComputer.QuadricContactResidual.normalDerivative_relPrime :
    IsRelPrime F (NormalChart.normal F) := by sorry
