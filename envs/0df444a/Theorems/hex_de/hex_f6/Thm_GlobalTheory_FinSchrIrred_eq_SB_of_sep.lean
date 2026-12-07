-- Prove2me | Theorems.hex_de.hex_f6.Thm_GlobalTheory_FinSchrIrred_eq_SB_of_sep
-- name    : GlobalTheory.FinSchrIrred.eq_SB_of_sep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:39:23.741065+00:00
-- url     : https://prove2.me/theorems/def67888-7ae7-5050-9ea6-ad08eec47bb8
-- title:
--   Fin Schr Irred: eq SB of sep
-- statement:
--   The Fin Schr Irred construction uses the eq SB of sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergFiniteAdelicIrreducible.lean#L88-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergFiniteAdelicIrreducible.lean#L88-L114

import Mathlib
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_c5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFiniteAdelicIrreducible
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.FinHeis Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.FinSchrIrred
variable {X : Type} [TopologicalSpace X]
variable (A : Subalgebra ℂ (X → ℂ)) (hA : ∀ f ∈ A, IsLocallyConstant f)
  (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y)
include hA hsep
omit hA hsep

theorem GlobalTheory.FinSchrIrred.eq_SB_of_sep (N : Submodule ℂ (X → ℂ)) (hN : N ≤ SB X)
    (hs : ∀ x y : X, x ≠ y → ∃ f ∈ mult N, f x ≠ f y) (hz : ∀ x : X, ∃ g ∈ N, g x ≠ 0) : N = SB X := by sorry
