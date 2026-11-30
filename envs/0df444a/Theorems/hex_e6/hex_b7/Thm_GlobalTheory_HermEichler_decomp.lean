-- Prove2me | Theorems.hex_e6.hex_b7.Thm_GlobalTheory_HermEichler_decomp
-- name    : GlobalTheory.HermEichler.decomp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:59:31.011451+00:00
-- url     : https://prove2.me/theorems/e6b770d3-d2e2-4ad5-96a0-60fd41f6afac
-- title:
--   Herm Eichler: decomp
-- statement:
--   The Herm Eichler construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L176-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L176-L201

import Mathlib
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HermEichler

theorem GlobalTheory.HermEichler.decomp {K : Type} [Field K] {c : K →+* K} {n m : ℕ} {J : Matrix (Fin n) (Fin n) K} {x y : Fin n → K}
    {ι : Matrix (Fin n) (Fin m) K} (hn : m + 2 = n) (hxy : hf c J x y = 1) (hyx : hf c J y x = 1) (hxx : hf c J x x = 0)
    (hyy : hf c J y y = 0) (hιx : ∀ z, hf c J (ι *ᵥ z) x = 0) (hιy : ∀ z, hf c J (ι *ᵥ z) y = 0)
    (hinj : Function.Injective ι.mulVec) (t : Fin n → K) : ∃ (s r : K) (z : Fin m → K), t = s • x + ι *ᵥ z + r • y := by sorry
