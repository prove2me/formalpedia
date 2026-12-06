-- Prove2me | Theorems.hex_e2.hex_b5.Thm_GlobalTheory_StabRef_mem_stabL_iff
-- name    : GlobalTheory.StabRef.mem_stabL_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:09:45.021671+00:00
-- url     : https://prove2.me/theorems/e2b57664-1b6c-5981-a2f1-8e8661b14ed6
-- title:
--   Stab Ref: mem stab L iff
-- statement:
--   The Stab Ref construction uses the mem stab L iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemStabLIff.lean#L158-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemStabLIff.lean#L158-L182

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_5e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FreeN
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.StabRef
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem GlobalTheory.StabRef.mem_stabL_iff : ∀ {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ), (q : E) ≠ 0 →
    ∀ (κ n c : ℕ), κ ≤ n → ∀ (γ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)),
    γ ∈ stabL E (n + c) (LocE.lamY P q n c fun i => i + 1) ↔
      (∀ p p', p < n + c → p' < n + c →
        IntAt P (LocE.entB q κ c n c n (fun i => i + 1) (fun i => i + 1) γ.toLinearMap p p')) ∧
      (∀ p p', p < n + c → p' < n + c →
        IntAt P (LocE.entB q κ c n c n (fun i => i + 1) (fun i => i + 1) (γ⁻¹ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)).toLinearMap p p')) := by sorry
