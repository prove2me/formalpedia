-- Prove2me | Theorems.hex_f0.hex_78.Thm_Eden_frequencyEvolution_sqrt_two
-- name    : Eden.frequencyEvolution_sqrt_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:54:27.433835+00:00
-- url     : https://prove2.me/theorems/f0785223-313b-49d5-93cc-4797ea96f5ec
-- title:
--   Eden: frequency Evolution sqrt two
-- statement:
--   The Eden construction uses the frequency Evolution sqrt two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/FrequencyEvolution.lean#L28-L29
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/FrequencyEvolution.lean#L28-L29

import Definitions.hex_b3.hex_52.Def_Eden_Evolution
import Definitions.hex_df.hex_a5.Def_Eden_InvariantSets
import Definitions.hex_ff.hex_cf.Def_Eden_FrequencyEvolution
set_option autoImplicit true
noncomputable section
open Eden

theorem Eden.frequencyEvolution_sqrt_two (c t : ℝ) :
    frequencyEvolution c (Real.sqrt 2) t = evolution c t := by sorry
