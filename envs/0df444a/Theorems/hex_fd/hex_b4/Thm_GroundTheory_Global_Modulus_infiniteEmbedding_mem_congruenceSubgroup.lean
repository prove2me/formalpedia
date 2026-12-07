-- Prove2me | Theorems.hex_fd.hex_b4.Thm_GroundTheory_Global_Modulus_infiniteEmbedding_mem_congruenceSubgroup
-- name    : GroundTheory.Global.Modulus.infiniteEmbedding_mem_congruenceSubgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:49:49.419564+00:00
-- url     : https://prove2.me/theorems/fdb4dbad-2d66-5e62-a511-86a7c714af2d
-- title:
--   Modulus: infinite Embedding mem congruence Subgroup
-- statement:
--   The Modulus construction uses the infinite Embedding mem congruence Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/Conductor.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/Conductor.lean#L37-L44

import Mathlib
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Definitions.hex_63.hex_53.Def_GroundTheory_GlobalFields_ClassFieldConsequences_Conductor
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
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup SemiLocal WithZero Function
open scoped NumberField.LiesOver
noncomputable section
universe u
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.Modulus
variable (𝔪 : Modulus K)

theorem GroundTheory.Global.Modulus.infiniteEmbedding_mem_congruenceSubgroup {w : InfinitePlace K}
    (hw : ∀ w' ∈ 𝔪.real, w'.1 ≠ w) (a : (w.Completion)ˣ) :
    infiniteEmbedding w a ∈ 𝔪.congruenceSubgroup := by sorry
