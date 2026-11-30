-- Prove2me | Theorems.hex_f5.hex_5c.Thm_GroundTheory_Global_isFundamentalDomain_of_existsUnique
-- name    : GroundTheory.Global.isFundamentalDomain_of_existsUnique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:47:16.512321+00:00
-- url     : https://prove2.me/theorems/f55c0093-267b-4689-8a1a-4d42e0485b4d
-- title:
--   Global: is Fundamental Domain of exists Unique
-- statement:
--   The Global construction uses the is Fundamental Domain of exists Unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateTheta.lean#L59-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateTheta.lean#L59-L73

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem GroundTheory.Global.isFundamentalDomain_of_existsUnique {S : Set (normOneSubgroup K)} (hS : MeasurableSet S)
    (h : ∀ u, ∃! ξ : Kˣ, u * diagonalToNormOne K ξ ∈ S) (μ : Measure (normOneSubgroup K)) :
    IsFundamentalDomain (diagonalNormOne K).op S μ := by sorry
