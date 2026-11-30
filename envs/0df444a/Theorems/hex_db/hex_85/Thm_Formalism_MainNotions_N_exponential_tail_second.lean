-- Prove2me | Theorems.hex_db.hex_85.Thm_Formalism_MainNotions_N_exponential_tail_second
-- name    : Formalism.MainNotions.N.exponential_tail_second
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:32:50.962138+00:00
-- url     : https://prove2.me/theorems/db8500aa-a119-5191-8b9d-a9c519e72e42
-- title:
--   N: exponential tail second
-- statement:
--   The N construction uses the exponential tail second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ThetaScalarFamilyOfEigenvalue.lean#L160-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ThetaScalarFamilyOfEigenvalue.lean#L160-L180

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions Filter Topology

theorem Formalism.MainNotions.N.exponential_tail_second (x y f m : ℝ) (q d : ℕ) (hx0 : 0 < x) (hy : 0 < y) (hm0 : 0 ≤ m)
    (hf : f ≤ 2 * x ^ 3) (hm : m ≤ 2 * x ^ 3) (hq : y ≤ Real.log q) (hd : y ≤ Real.log d) :
    f * m / ((min q d : ℕ) : ℝ) ≤ 4 * x ^ 6 * Real.exp (-(1 * y)) := by sorry
