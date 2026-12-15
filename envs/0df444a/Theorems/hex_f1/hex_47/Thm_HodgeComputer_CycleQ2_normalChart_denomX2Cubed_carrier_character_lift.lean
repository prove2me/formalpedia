-- Prove2me | Theorems.hex_f1.hex_47.Thm_HodgeComputer_CycleQ2_normalChart_denomX2Cubed_carrier_character_lift
-- name    : HodgeComputer.CycleQ2.normalChart_denomX2Cubed_carrier_character_lift
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-24T22:51:36.476355+00:00
-- url     : https://prove2.me/theorems/f14712ee-4304-4369-9550-3dc8d529afa1
-- statement:
--   Let $F$ be the cyclic sextic and $\mathtt{denomX2Cubed}=X_2^3$, with sixth-root weights $(2,1,0,3,2,1)$.
--
--   Given any homogeneous numerators $W_j$ of degree $10$ and homogeneous quotient $Q$ of degree $10$ satisfying the carrier identity $\mathrm{divergenceCarrier}(S,W)=F^2 Q$, there exist character-pure replacements $W'_j$ and $Q'$ of the same degrees, with $\chi(Q')=1$ and $\chi(W'_j)$ equal to the fixed numerator characters $(0,5,2,1,0)$, that still satisfy the carrier identity.
--
--   This is the character-lift half of the graded carrier system: sixth-root projection preserves the equation.
-- source:
--   Character-lift half of HodgeComputer.CycleQ2.normalChart_denomX2Cubed_carrier_system (Prove2Me 8cd02786).

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter
import Definitions.hex_53.hex_b8.Def_HodgeComputerCycleQ2DenomX2Cubed

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2

theorem HodgeComputer.CycleQ2.normalChart_denomX2Cubed_carrier_character_lift
    (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n)
    (hW : ∀ j, (W j).IsHomogeneous (3 + 7))
    (hQ : Q.IsHomogeneous (2 * 3 + 4))
    (heq : divergenceCarrier denomX2Cubed W = (F : AmbientPoly n) ^ 2 * Q) :
    ∃ (W' : Fin 5 → AmbientPoly n) (Q' : AmbientPoly n),
      (∀ j, (W' j).IsHomogeneous (3 + 7)) ∧
      Q'.IsHomogeneous (2 * 3 + 4) ∧
      IsCharacter 1 (Q' : AmbientPoly 5) ∧
      (∀ j, IsCharacter (numeratorCharacter j) (W' j : AmbientPoly 5)) ∧
      divergenceCarrier denomX2Cubed W' = (F : AmbientPoly n) ^ 2 * Q' := by
  sorry
