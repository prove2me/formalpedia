-- Prove2me | Theorems.hex_f3.hex_13.Thm_GroundTheory_Global_conj_absNorm_cpow_neg_conj
-- name    : GroundTheory.Global.conj_absNorm_cpow_neg_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:57.920536+00:00
-- url     : https://prove2.me/theorems/f313671a-5f97-5443-8403-955cc8043d10
-- title:
--   Global: conj abs Norm cpow neg conj
-- statement:
--   The Global construction uses the conj abs Norm cpow neg conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L309-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L309-L314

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

theorem GroundTheory.Global.conj_absNorm_cpow_neg_conj (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    conj ((Ideal.absNorm v.asIdeal : ℂ) ^ (-conj s)) = (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) := by sorry
