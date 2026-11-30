-- Prove2me | Theorems.hex_ef.hex_be.Thm_GlobalTheory_AlgInfChar_exists_joint_eigenvector
-- name    : GlobalTheory.AlgInfChar.exists_joint_eigenvector
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:05:50.652902+00:00
-- url     : https://prove2.me/theorems/efbefd33-7c23-5878-b17e-f4b68857f83b
-- title:
--   Alg Inf Char: exists joint eigenvector
-- statement:
--   The Alg Inf Char construction uses the exists joint eigenvector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L14-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L14-L38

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
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem GlobalTheory.AlgInfChar.exists_joint_eigenvector {ι : Type} (T : ι → Module.End ℂ V) (hT : ∀ i j, T i * T j = T j * T i)
    (W : Submodule ℂ V) (h0 : W ≠ ⊥) (hW : ∀ i, ∀ v ∈ W, T i v ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∃ c : ι → ℂ, ∀ i, T i v = c i • v := by sorry
