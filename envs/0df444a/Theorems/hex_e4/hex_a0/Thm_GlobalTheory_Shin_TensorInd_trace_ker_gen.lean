-- Prove2me | Theorems.hex_e4.hex_a0.Thm_GlobalTheory_Shin_TensorInd_trace_ker_gen
-- name    : GlobalTheory.Shin.TensorInd.trace_ker_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:11:17.015693+00:00
-- url     : https://prove2.me/theorems/e4a05021-0668-4646-90a4-8bd9f8bccca3
-- title:
--   Tensor Ind: trace ker gen
-- statement:
--   The Tensor Ind construction uses the trace ker gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorInductionChar.lean#L121-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorInductionChar.lean#L121-L156

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_9f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_MatrixTraceIffIsCharacterOverSubfieldComplex
import Definitions.hex_9b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorInductionChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.TensorInd
variable {G Γ : Type} [Group G] [Group Γ] [Fintype Γ] {d : ℕ}

theorem GlobalTheory.Shin.TensorInd.trace_ker_gen (ρ : G →* GL (Fin d) ℂ) (φ : Γ →* MulAut G) (s : Γ)
    (hs : ∀ t : Γ, t ∈ Subgroup.zpowers s) (δ : G) :
    Matrix.trace (ker ρ φ δ s) = Matrix.trace (((List.range (Nat.card Γ)).map
      fun i => (ρ (φ (s ^ i) δ) : Matrix (Fin d) (Fin d) ℂ)).prod) := by sorry
