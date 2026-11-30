-- Prove2me | Theorems.hex_f8.hex_12.Thm_Formalism_MainNotions_S_Pv_LemmaJ_measurable_conjL
-- name    : Formalism.MainNotions.S.Pv.LemmaJ.measurable_conjL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:27:13.05916+00:00
-- url     : https://prove2.me/theorems/f812093e-44d4-52bb-ac7e-525774c50e1e
-- title:
--   Lemma J: measurable conj L
-- statement:
--   The Lemma J construction uses the measurable conj L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/AmpRootCut.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/AmpRootCut.lean#L71-L76

import Definitions.hex_84.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpUnif
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_62.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpRootCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.LemmaJ
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S

theorem Formalism.MainNotions.S.Pv.LemmaJ.measurable_conjL {k r : ℕ} (a b : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    Measurable (fun x : Mt k r => fun i j => (a * Matrix.of x * b) i j) := by sorry
