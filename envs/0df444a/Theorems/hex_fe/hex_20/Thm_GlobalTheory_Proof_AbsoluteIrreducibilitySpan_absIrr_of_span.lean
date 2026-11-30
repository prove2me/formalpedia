-- Prove2me | Theorems.hex_fe.hex_20.Thm_GlobalTheory_Proof_AbsoluteIrreducibilitySpan_absIrr_of_span
-- name    : GlobalTheory.Proof.AbsoluteIrreducibilitySpan.absIrr_of_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:18:58.198789+00:00
-- url     : https://prove2.me/theorems/fe20c8cd-6d92-5b42-a115-6de0c3ff23c8
-- title:
--   Absolute Irreducibility Span: abs Irr of span
-- statement:
--   The Absolute Irreducibility Span construction uses the abs Irr of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AbsoluteIrreducibilitySpan.lean#L10-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AbsoluteIrreducibilitySpan.lean#L10-L71

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_80.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerCrystallineCocycles
import Definitions.hex_ea.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsoluteIrreducibilitySpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.AbsoluteIrreducibilitySpan
open Formalism.MainNotions.N

theorem GlobalTheory.Proof.AbsoluteIrreducibilitySpan.absIrr_of_span {Γ k : Type} [Group Γ] [Field k] {a : ℕ} (ha : 0 < a) (ρ : Γ →* GL (Fin a) k)
    (M : Γ → Matrix (Fin a) (Fin a) k) (c : Γ → k)
    (hM : ∀ g, M g = c g • (ρ g : Matrix (Fin a) (Fin a) k))
    (h : Submodule.span k (Set.range M) = ⊤) : AbsIrrSub ρ ⊤ := by sorry
