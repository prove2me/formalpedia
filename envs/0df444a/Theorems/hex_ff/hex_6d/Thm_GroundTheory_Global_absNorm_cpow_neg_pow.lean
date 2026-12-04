-- Prove2me | Theorems.hex_ff.hex_6d.Thm_GroundTheory_Global_absNorm_cpow_neg_pow
-- name    : GroundTheory.Global.absNorm_cpow_neg_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:52:45.838633+00:00
-- url     : https://prove2.me/theorems/ff6d6791-f1f5-5d6b-83b8-462513d3ff0c
-- title:
--   Global: abs Norm cpow neg pow
-- statement:
--   The Global construction uses the abs Norm cpow neg pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L111-L113

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField Filter Topology ComplexConjugate
open GroundTheory GroundTheory.Global
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.Global.absNorm_cpow_neg_pow (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) (m : ℕ) :
    ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ m = (Ideal.absNorm v.asIdeal : ℂ) ^ (-(m * s)) := by sorry
