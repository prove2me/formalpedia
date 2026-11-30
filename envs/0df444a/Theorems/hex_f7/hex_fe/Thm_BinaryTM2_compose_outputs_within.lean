-- Prove2me | Theorems.hex_f7.hex_fe.Thm_BinaryTM2_compose_outputs_within
-- name    : BinaryTM2.compose_outputs_within
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T14:08:57.017865+00:00
-- url     : https://prove2.me/theorems/f7fef967-689c-40ea-ba96-e7b557308182
-- title:
--   Sequential composition for exact step bounds on Boolean multistack machines
-- statement:
--   For any two Boolean-input/Boolean-output multistack Turing machines there is one ordinary multistack machine composing their successful runs in $t+u+2(|y|+1)$ steps, where $y$ is the intermediate word.
-- source:
--   Auxiliary complexity result for clocked oracle composition in High-Multiplicity Bin Packing. Boolean specialization of IntConeFPT.runsWithin_chain.

import Mathlib
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin

namespace BinaryTM2

theorem compose_outputs_within (M N : Turing.TM2ComputableAux Bool Bool) :
    ∃ W : Turing.TM2ComputableAux Bool Bool, ∀ (x y z : List Bool) (t u : ℕ),
      HMBinPacking.OutputsWithin M x y t → HMBinPacking.OutputsWithin N y z u →
      HMBinPacking.OutputsWithin W x z (t+u+2*(y.length+1)) := by sorry

end BinaryTM2
