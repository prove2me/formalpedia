-- Prove2me | Theorems.hex_f1.hex_de.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_path_bounds_and_shapePoly
-- name    : Formalism.CohomologicalDescent.BinaryFormsExample.path_bounds_and_shapePoly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:32:21.091065+00:00
-- url     : https://prove2.me/theorems/f1de866e-4e6e-5056-a292-189f93682129
-- title:
--   Binary Forms Example: path bounds and shape Poly
-- statement:
--   The Binary Forms Example construction uses the path bounds and shape Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L565-L593
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L565-L593

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization

theorem Formalism.CohomologicalDescent.BinaryFormsExample.path_bounds_and_shapePoly {q n : ℕ} (κ : ℕ → Fin q → ℕ) (ρ : Fin n → Fin q)
    (hstep : ∀ j : Fin n, κ (j.val + 1) = κ j.val + Pi.single (ρ j) 1) :
    ∀ m ≤ n, (∀ b, κ 0 b ≤ κ m b ∧ κ m b ≤ κ 0 b + m) ∧ ∑ b, κ m b = ∑ b, κ 0 b + m ∧
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m), (X - C ((κ j.val (ρ j) : ℤ) - ((ρ j).val : ℤ)) : ℤ[X]) =
        shapePoly (κ 0) (κ m) := by sorry
