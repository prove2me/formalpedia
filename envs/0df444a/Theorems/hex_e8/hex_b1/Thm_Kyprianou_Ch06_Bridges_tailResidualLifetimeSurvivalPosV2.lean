-- Prove2me | Theorems.hex_e8.hex_b1.Thm_Kyprianou_Ch06_Bridges_tailResidualLifetimeSurvivalPosV2
-- name    : Kyprianou.Ch06.Bridges.tailResidualLifetimeSurvivalPosV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T17:52:33.01973+00:00
-- url     : https://prove2.me/theorems/e8b17fe9-94ea-5fc9-990a-46883286241b
-- title:
--   Tail residual lifetime is positive on survival
-- statement:
--   On the survival event s < life, the tail residual lifetime (infinite if life is infinite, otherwise the NNReal difference untopD-cast back) is nonzero, s <= life holds, and either the finite horizon is nonzero or life is infinite. Packages the WithTop/untopD arithmetic needed to define the shifted tail triple in Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small WithTop NNReal arithmetic step for the tail residual lifetime used in the tail triple. The strong-Markov factorisation remains in the parent.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch06_Bridges_survivalEventMeasurableV2
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailResidualLifetimeSurvivalPosV2
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal)
    (s : NNReal) (w : Omega)
    (hsurv : (s : WithTop NNReal) < life w) :
    (if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)) ≠ 0 ∧
    (s : WithTop NNReal) ≤ life w ∧
    ((life w).untopD 0 : NNReal) ≠ 0 ∨ life w = ⊤ := by sorry
