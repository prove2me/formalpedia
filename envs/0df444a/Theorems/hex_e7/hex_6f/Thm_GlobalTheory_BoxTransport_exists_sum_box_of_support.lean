-- Prove2me | Theorems.hex_e7.hex_6f.Thm_GlobalTheory_BoxTransport_exists_sum_box_of_support
-- name    : GlobalTheory.BoxTransport.exists_sum_box_of_support
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:04:04.23509+00:00
-- url     : https://prove2.me/theorems/e76f22a5-f040-5651-b668-1ececf254a1e
-- title:
--   Box Transport: exists sum box of support
-- statement:
--   The Box Transport construction uses the exists sum box of support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantBilinearDoubleCoset.lean#L21-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantBilinearDoubleCoset.lean#L21-L51

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_a9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatBoxDecomposition
import Definitions.hex_d0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClopenIntegrabilityFullRankOrbit
import Definitions.hex_e8.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentInvariantFunctionalTwoDim
import Definitions.hex_33.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearDoubleCoset
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BoxTransport
open GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.RankCoinv.Decomp GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.BoxTransport.exists_sum_box_of_support {n d : ℕ} {ϖ : kˣ} (hϖ : IsUnif ϖ) (Φ : fullRk k n d)
    (U : Set (Matrix (Fin n) (Fin d) k)) (hU : ∀ X, Φ.1 X ≠ 0 → X ∈ U) :
    ∃ m₁ : ℕ, ∀ m ≥ m₁, ∃ (s : Finset (Matrix (Fin n) (Fin d) k)) (b : Matrix (Fin n) (Fin d) k → fullRk k n d),
      (∀ c ∈ s, (b c).1 = boxFn ϖ c (fun _ => m) ∧ c ∈ U) ∧ Φ = ∑ c ∈ s, Φ.1 c • b c := by sorry
