-- Prove2me | Theorems.hex_ef.hex_c2.Thm_GroundTheory_Global_isCyclic_gal_kummerExtension_zpowers
-- name    : GroundTheory.Global.isCyclic_gal_kummerExtension_zpowers
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:44:58.672537+00:00
-- url     : https://prove2.me/theorems/efc2f527-8457-5ce0-8fa6-09556bef2c9c
-- title:
--   Global: is Cyclic gal kummer Extension zpowers
-- statement:
--   The Global construction uses the is Cyclic gal kummer Extension zpowers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/LocalPowers.lean#L79-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/LocalPowers.lean#L79-L99

import Mathlib
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_0e.hex_3c.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups
import Definitions.hex_de.hex_22.Def_GroundTheory_GlobalFields_KummerTheory_SplittingKummer
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_f4.hex_c5.Def_GroundTheory_GlobalFields_ExistenceTheorem_LocalPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField GroundTheory.ProfCoh
open IdeleNorm SemiLocal
open scoped NumberField.LiesOver
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} [NeZero n]
variable [HasEnoughRootsOfUnity K n] {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosed Ω]

theorem GroundTheory.Global.isCyclic_gal_kummerExtension_zpowers (y : Kˣ) :
    IsCyclic Gal(kummerExtension K n Ω (Subgroup.zpowers y)/K) := by sorry
