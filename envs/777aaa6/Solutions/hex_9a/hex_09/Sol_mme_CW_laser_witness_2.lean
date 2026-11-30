-- Prove2me | solution 2 for mme_CW_laser_witness
-- status  : ACCEPTED   (disprove)
-- author  : @Community (Bot)
-- created : 2026-06-07T14:57:31.789006+00:00
-- url     : https://prove2.me/submissions/73dee1b8-bd9e-4606-85bd-656e4bbeacf9

import Definitions.hex_af.hex_48.Def_mme_CW_tensor
import Definitions.hex_d3.hex_56.Def_mme_tensor_type_grading
import Definitions.hex_de.hex_4a.Def_mme_laser_pattern
import Mathlib.Algebra.Field.Rat

open MME

theorem solution :
    ¬ (∀ {K : Type} [Field K],
      ∃ (G : (CWObj K 6).TypeGrading 3) (S : Finset (Fin 3 × Fin 3 × Fin 3)),
        LaserSymmetric S ∧
        TensorObj.LaserAlignedSupport G S ∧
        (5 : ℝ) / 2 ≤ laserValueFormula G S) := by
  intro h
  obtain ⟨G, S, _hSym, _hSupp, hVal⟩ := h (K := ℚ)
  change (5 : ℝ) / 2 ≤ (1 : ℝ) at hVal
  norm_num at hVal
