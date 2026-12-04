-- Prove2me | Theorems.hex_e0.hex_d6.Thm_GlobalTheory_GramParity_gram_parity_gen
-- name    : GlobalTheory.GramParity.gram_parity_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:38:34.156197+00:00
-- url     : https://prove2.me/theorems/e0d6ea98-b346-5a1c-8fc0-94eb7c803dc7
-- title:
--   Gram Parity: gram parity gen
-- statement:
--   The Gram Parity construction uses the gram parity gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvenOrdLConjGramDetOfUnitGramAdicCompletion.lean#L82-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvenOrdLConjGramDetOfUnitGramAdicCompletion.lean#L82-L108

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_44.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenOrdLConjGramDetOfUnitGramAdicCompletion
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.GramParity

theorem GlobalTheory.GramParity.gram_parity_gen {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
    (σ : L →+* L) (hσ : ∀ x, Valued.v (σ x) = Valued.v x) (n : ℕ) (V : Submodule L (Fin n → L))
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (b : Module.Basis ι L V)
    (c : Module.Basis κ L V)
    (hc : Valued.v (Matrix.of fun i j => ∑ k, σ ((c i : Fin n → L) k) * (c j : Fin n → L) k).det = 1) :
    (-1 : ℂ) ^ ordL (Matrix.of fun i j => ∑ k, σ ((b i : Fin n → L) k) * (b j : Fin n → L) k).det = 1 := by sorry
