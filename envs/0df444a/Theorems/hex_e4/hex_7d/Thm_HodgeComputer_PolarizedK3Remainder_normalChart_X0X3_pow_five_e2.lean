-- Prove2me | Theorems.hex_e4.hex_7d.Thm_HodgeComputer_PolarizedK3Remainder_normalChart_X0X3_pow_five_e2
-- name    : HodgeComputer.PolarizedK3Remainder.normalChart_X0X3_pow_five_e2
-- status  : Open
-- author  : @pageman
-- created : 2026-11-28T08:44:02.82405+00:00
-- url     : https://prove2.me/theorems/e47db582-af56-4a39-aca3-e88d364d6cc3
-- title:
--   Degree-ten $E_2$ at the even denominator $(X_0 X_3)^5$
-- statement:
--   Let $F$ and $A$ be the polarized-k3-remainder instance and set $S=(X_0 X_3)^5$. Prove that the NormalChart residue equation $E_2$ is solvable at this fixed even denominator: there exist homogeneous $W_j$ of degree $11$ and a quotient $Q$ with
--   $$\operatorname{residue}_{F,A}(S,W)=F\cdot Q.$$
--   Together with legality of $S$ this yields an alternative specialization of `normalChart_degree_ten_e2`, intended when the $X_0^{10}$ Koszul leaf remains inert.
-- source:
--   docs/05-computation.md §5.2–5.3; CycleQ2 fix-S E2; discussion #115 even denominator; polarized-k3-remainder

import Definitions.hex_47.hex_d1.Def_HodgeComputerPolarizedK3Remainder
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_ad.hex_bd.Def_DiamondCertificate
set_option autoImplicit false
open HodgeComputer HodgeComputer.PolarizedK3Remainder MvPolynomial

theorem HodgeComputer.PolarizedK3Remainder.normalChart_X0X3_pow_five_e2 :
    let S : AmbientPoly n :=
      ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6))) ^ (5 : ℕ)
    ∃ (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      (∀ j, (W j).IsHomogeneous 11) ∧
      NormalChart.residue F A S W = F * Q := by sorry
