-- Prove2me | Theorems.hex_ee.hex_43.Thm_Formalism_HermitianLatticeCounting_P_integrable_cutoff_below
-- name    : Formalism.HermitianLatticeCounting.P.integrable_cutoff_below
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:37:10.061524+00:00
-- url     : https://prove2.me/theorems/ee4394e2-a6de-41dc-8e9f-1d0251857253
-- title:
--   P: integrable cutoff below
-- statement:
--   The P construction uses the integrable cutoff below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FlagUnipotentLattices/MinkowskiFactorialBounds/BlockMinorSumCounterexample.lean#L134-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FlagUnipotentLattices/MinkowskiFactorialBounds/BlockMinorSumCounterexample.lean#L134-L137

import Definitions.hex_74.hex_e8.Def_Formalism_FlagUnipotentLattices_UnipotentStabiliserCharacterisation
import Definitions.hex_ad.hex_b6.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorSumCounterexample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P
open Finset Real MeasureTheory NumberField Formalism.HermitianLatticeCounting.ExpansionTerms

theorem Formalism.HermitianLatticeCounting.P.integrable_cutoff_below {K L : ℝ} (hK : 0 ≤ K) :
    IntegrableOn (fun y : ℝ => y * TruncationCutoff K L y) (Set.Ioc 0 L) := by sorry
