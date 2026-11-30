-- Prove2me | Theorems.hex_f3.hex_5f.Thm_Formalism_GM_MeanGammaLemmas_neglog_nat
-- name    : Formalism.GM.MeanGammaLemmas.neglog_nat
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:48:12.159542+00:00
-- url     : https://prove2.me/theorems/f35fd7c5-b7cf-42ff-a331-cbbf40d9bcfd
-- title:
--   Mean Gamma Lemmas: neglog nat
-- statement:
--   The Mean Gamma Lemmas construction uses the neglog nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/MeanGam.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/MeanGam.lean#L44-L47

import Definitions.hex_df.hex_dd.Def_Formalism_MahlerMeasure_StatementTM
import Definitions.hex_03.hex_f9.Def_Formalism_MahlerMeasure_GamInt
import Definitions.hex_50.hex_d9.Def_Formalism_MahlerMeasure_LegendreDigits
import Definitions.hex_f6.hex_bc.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_MeanGam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.MeanGammaLemmas
open Polynomial Finset

theorem Formalism.GM.MeanGammaLemmas.neglog_nat (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (hn : n ≠ 0) :
    -Real.logb p ‖(n : ℚ_[p])‖ = padicValNat p n := by sorry
