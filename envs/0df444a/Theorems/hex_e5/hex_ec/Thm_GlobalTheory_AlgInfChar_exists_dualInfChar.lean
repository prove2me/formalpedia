-- Prove2me | Theorems.hex_e5.hex_ec.Thm_GlobalTheory_AlgInfChar_exists_dualInfChar
-- name    : GlobalTheory.AlgInfChar.exists_dualInfChar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:15:42.878653+00:00
-- url     : https://prove2.me/theorems/e5ec6eef-4f01-5a95-8ac1-62fa1b5496be
-- title:
--   Alg Inf Char: exists dual Inf Char
-- statement:
--   The Alg Inf Char construction uses the exists dual Inf Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L573-L606
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L573-L606

import Mathlib
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Topology GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL
open GlobalTheory GlobalTheory.AlgInfChar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]

theorem GlobalTheory.AlgInfChar.exists_dualInfChar (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Ξ : AlgRep E a)
    (τ : E →+* ℂ) : ∃ m : Multiset ℂ, HasDualInfChar Ξ τ m ∧ m.Nodup ∧
      ∀ z ∈ m, ∃ n : ℤ, z = (n : ℂ) + ((a : ℂ) - 1) / 2 := by sorry
