-- Prove2me | Theorems.hex_e6.hex_1b.Thm_GroundTheory_Global_cosetAverage_smul
-- name    : GroundTheory.Global.cosetAverage_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:50.539127+00:00
-- url     : https://prove2.me/theorems/e61bcccf-c0e0-513c-acf6-3e06b42b98f8
-- title:
--   Global: coset Average smul
-- statement:
--   The Global construction uses the coset Average smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L38-L42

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
variable {G : Type*} [Group G]

theorem GroundTheory.Global.cosetAverage_smul (I : Subgroup G) [Finite I] (c : ℂ) (f : G → ℂ) (g : G) :
    cosetAverage I (c • f) g = c * cosetAverage I f g := by sorry
