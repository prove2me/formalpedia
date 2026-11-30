-- Prove2me | Theorems.hex_ec.hex_ed.Thm_GlobalTheory_CuspFactor_regular_of_distinct
-- name    : GlobalTheory.CuspFactor.regular_of_distinct
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:28:28.566482+00:00
-- url     : https://prove2.me/theorems/eced5075-6801-5f66-833b-efcffc9b896b
-- title:
--   Cusp Factor: regular of distinct
-- statement:
--   The Cusp Factor construction uses the regular of distinct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L300-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L300-L307

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspFactor
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke Representation
variable {F : Type} [Field F] {r : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {V' : Type} [AddCommGroup V'] [Module ℂ V']

theorem GlobalTheory.CuspFactor.regular_of_distinct [Finite F] {b : Fin r → ℕ} {σ : Representation ℂ (blockTri (κ := F) b) V}
    (hσ : IsCuspDatum b σ) (hd : BlockEmbeddingFactors.DistinctFactors b σ) :
    ∃ (d : ℕ → ℕ) (W : ℕ → Type) (_ : ∀ c, AddCommGroup (W c)) (_ : ∀ c, Module ℂ (W c))
      (ρ : ∀ c, Representation ℂ (GL (Fin (d c)) F) (W c)), BlockProductIsomorphism.IsRegularCusp b σ d W ρ := by sorry
