-- Prove2me | Theorems.hex_ff.hex_f1.Thm_Formalism_L2_GenusGluing_Gen_weakApproximation_unitary
-- name    : Formalism.L2.GenusGluing.Gen.weakApproximation_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:51:05.036333+00:00
-- url     : https://prove2.me/theorems/fff184a7-ef0a-50b7-b2c5-c582a08e162c
-- title:
--   Gen: weak Approximation unitary
-- statement:
--   The Gen construction uses the weak Approximation unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/FinalW.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/FinalW.lean#L23-L23

import Definitions.hex_28.hex_39.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_LocalAdelicEquivHolds
import Definitions.hex_df.hex_5b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_EvaluationNeZeroHolds
import Definitions.hex_81.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_DetAddDiagonalCons
import Definitions.hex_e5.hex_4b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_ApproximationAdelicHolds
import Definitions.hex_ed.hex_2b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_Cayley
import Definitions.hex_e5.hex_e6.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_WeakApproxAllOf
import Definitions.hex_46.hex_39.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FinalW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.GenusGluing.Gen.weakApproximation_unitary (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) : WeakApproxU hc n := by sorry
