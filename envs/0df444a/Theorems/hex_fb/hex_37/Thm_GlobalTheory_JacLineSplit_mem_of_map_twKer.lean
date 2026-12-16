-- Prove2me | Theorems.hex_fb.hex_37.Thm_GlobalTheory_JacLineSplit_mem_of_map_twKer
-- name    : GlobalTheory.JacLineSplit.mem_of_map_twKer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:10:35.107842+00:00
-- url     : https://prove2.me/theorems/fb373b8e-819d-577c-a8ab-133889c94de9
-- title:
--   Jac Line Split: mem of map tw Ker
-- statement:
--   The Jac Line Split construction uses the mem of map tw Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedLocalVectorSplit.lean#L23-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedLocalVectorSplit.lean#L23-L41

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_c3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
import Definitions.hex_d0.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterSmoothUnitary
import Definitions.hex_46.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedLineKernelDecomposition
import Definitions.hex_59.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPlaceInducedIntertwinerExistsStatement
import Definitions.hex_b6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedLocalPlaceExtensionStatement
import Definitions.hex_74.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedLocalVectorSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
open GlobalTheory GlobalTheory.JacLineSplit
variable {Φ I G : Type} [AddCommGroup Φ] [Module ℂ Φ] [AddCommGroup I] [Module ℂ I] [Group G]

theorem GlobalTheory.JacLineSplit.mem_of_map_twKer (π : Representation ℂ G I) (N : Subgroup G) (P : Φ →ₗ[ℂ] I) (S J A : Submodule ℂ Φ)
    (hAJ : A ≤ J) (q : G) (hsurj : ∀ f, ∃ φ ∈ S, P φ = f) (hker : ∀ φ ∈ S, P φ = 0 → φ ∈ A)
    (hlift : ∀ n ∈ N, ∀ ψ ∈ S, ∃ ψ₁ ∈ S, ψ₁ - ψ ∈ J ∧ P ψ₁ = π (q * n * q⁻¹) (P ψ)) :
    ∀ z ∈ twKer π N 1, ∀ ψ ∈ S, P ψ = π q z → ψ ∈ J := by sorry
