-- Prove2me | Theorems.hex_eb.hex_fe.Thm_GroundTheory_Global_FiniteSubfield_comap_smul
-- name    : GroundTheory.Global.FiniteSubfield.comap_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:30:15.044222+00:00
-- url     : https://prove2.me/theorems/ebfe18d1-4b8a-5a56-8adf-54c2d1467172
-- title:
--   Finite Subfield: comap smul
-- statement:
--   The Finite Subfield construction uses the comap smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/PrimesAbove.lean#L37-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/PrimesAbove.lean#L37-L51

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_1e.hex_57.Def_GroundTheory_GlobalFields_CyclotomicCharacters_DegreeDecomposition
import Definitions.hex_15.hex_71.Def_GroundTheory_GlobalFields_GlobalReciprocity_PrimesAbove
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
open IsDedekindDomain NumberField IntermediateField
open scoped Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.FiniteSubfield
variable (P : Ideal (𝓞 ℚ̄)) [P.IsPrime] (hP : P ≠ ⊥)
variable {P}
omit [P.IsPrime]

theorem GroundTheory.Global.FiniteSubfield.comap_smul {F E : FiniteSubfield} [Fact (F ≤ E)]
    [(E.1.fixingSubgroup.subgroupOf F.1.fixingSubgroup).Normal] (g : F.1.fixingSubgroup) :
    ((g : ℚ̄ ≃ₐ[ℚ] ℚ̄) • P).comap (algebraMap (𝓞 E.1) (𝓞 ℚ̄)) =
      restrictHom (E := E) g • P.comap (algebraMap (𝓞 E.1) (𝓞 ℚ̄)) := by sorry
