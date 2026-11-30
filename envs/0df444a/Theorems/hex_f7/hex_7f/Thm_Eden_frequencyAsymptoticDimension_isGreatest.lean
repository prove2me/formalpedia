-- Prove2me | Theorems.hex_f7.hex_7f.Thm_Eden_frequencyAsymptoticDimension_isGreatest
-- name    : Eden.frequencyAsymptoticDimension_isGreatest
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:57:04.162837+00:00
-- url     : https://prove2.me/theorems/f77fdfe2-896d-501b-9200-d19d1b99dad2
-- title:
--   Eden: frequency Asymptotic Dimension is Greatest
-- statement:
--   The Eden construction uses the frequency Asymptotic Dimension is Greatest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/FrequencyDimensions.lean#L112-L115
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/FrequencyDimensions.lean#L112-L115

import Definitions.hex_26.hex_bd.Def_Eden_FrequencySingularValues
import Definitions.hex_42.hex_5b.Def_Eden_DimensionConvergence
import Definitions.hex_a7.hex_e9.Def_Eden_FrequencyDimensions
set_option autoImplicit true
noncomputable section
open Set Filter Topology
open Eden

theorem Eden.frequencyAsymptoticDimension_isGreatest {c : ℝ} (hc : 4 < c) (ν : ℝ) :
    IsGreatest (frequencyAsymptoticDimension c ν '' attractor) (targetDimension c) := by sorry
