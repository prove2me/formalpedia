-- Prove2me | Theorems.hex_f9.hex_46.Thm_P2M_Formalism_CohomologicalDescent_LR_rowDiv_zero__7c46d3998445
-- name    : P2M_Formalism_CohomologicalDescent_LR_rowDiv_zero__7c46d3998445
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:18:09.209939+00:00
-- url     : https://prove2.me/theorems/f946b9a1-d6ae-51e6-ac86-7bf3512fb17b
-- title:
--   P2 M Formalism Cohomological Descent LR row Div zero  7c46d3998445: P2 M Formalism Cohomological Descent LR row Div zero  7c46d3998445
-- statement:
--   The P2 M Formalism Cohomological Descent LR row Div zero  7c46d3998445 construction uses the P2 M Formalism Cohomological Descent LR row Div zero  7c46d3998445 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/RowGenDerivative.lean#L101-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/RowGenDerivative.lean#L101-L108

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_0f.hex_60.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQHW
import Definitions.hex_36.hex_35.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQWordAdj
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_dd.hex_b5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RowGenDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility

theorem P2M_Formalism_CohomologicalDescent_LR_rowDiv_zero__7c46d3998445 {r n : ℕ} (a b : Fin r) (f : MvPolynomial (Fin r × Fin n) ℚ) : rowDiv ℚ a b 0 f = f := by sorry

alias «Formalism».«CohomologicalDescent».«LR».«rowDiv_zero'» := P2M_Formalism_CohomologicalDescent_LR_rowDiv_zero__7c46d3998445
