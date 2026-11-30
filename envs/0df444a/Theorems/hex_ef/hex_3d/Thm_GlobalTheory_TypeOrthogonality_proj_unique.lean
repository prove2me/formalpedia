-- Prove2me | Theorems.hex_ef.hex_3d.Thm_GlobalTheory_TypeOrthogonality_proj_unique
-- name    : GlobalTheory.TypeOrthogonality.proj_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:07:52.279561+00:00
-- url     : https://prove2.me/theorems/ef3d1532-49c8-5c8b-b259-497f765dd90a
-- title:
--   Type Orthogonality: proj unique
-- statement:
--   The Type Orthogonality construction uses the proj unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypeOrthOfAvTied.lean#L138-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypeOrthOfAvTied.lean#L138-L147

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
import Definitions.hex_d4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthOfAvTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TypeOrthogonality
open ComplexConjugate NumberField Formalism.L2 ReciprocityTheory.Aut Formalism.AUTREP
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {W : Type} [AddCommGroup W] [Module ℂ W]
variable (ρ : Representation ℂ (GQ L n) W) (B : (GAf L n → W) →ₗ⋆[ℂ] (GAf L n → W) →ₗ[ℂ] ℂ)
variable {ρ B}

theorem GlobalTheory.TypeOrthogonality.proj_unique (hB : Good ρ B) {S : Submodule ℂ (GAf L n → W)} (hS : S ≤ NG.AFall L n ρ)
    {u p q : GAf L n → W} (hp : p ∈ S) (hq : q ∈ S) (hpu : ∀ w ∈ S, B (u - p) w = 0)
    (hqu : ∀ w ∈ S, B (u - q) w = 0) : p = q := by sorry
