-- Prove2me | Theorems.hex_e0.hex_22.Thm_Formalism_CohomologicalDescent_Symmetrization_isAddTorsionFree_of_charZero_module
-- name    : Formalism.CohomologicalDescent.Symmetrization.isAddTorsionFree_of_charZero_module
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:37:36.101283+00:00
-- url     : https://prove2.me/theorems/e022c0b3-ce15-5ff1-9693-04fce57e8e3d
-- title:
--   Symmetrization: is Add Torsion Free of char Zero module
-- statement:
--   The Symmetrization construction uses the is Add Torsion Free of char Zero module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1524-L1527
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1524-L1527

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R]

theorem Formalism.CohomologicalDescent.Symmetrization.isAddTorsionFree_of_charZero_module (k : Type) {V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V] : IsAddTorsionFree V := by sorry
