-- Prove2me | Theorems.hex_f8.hex_05.Thm_GlobalTheory_CellScalarTwo_det_relProj
-- name    : GlobalTheory.CellScalarTwo.det_relProj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:43:23.404569+00:00
-- url     : https://prove2.me/theorems/f8052f78-9ffa-58d1-b5a4-1b4a90008ffd
-- title:
--   Cell Scalar Two: det rel Proj
-- statement:
--   The Cell Scalar Two construction uses the det rel Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarUniformizer.lean#L65-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarUniformizer.lean#L65-L79

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_24.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.CellScalarTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α β : Type} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
  {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {m' : β → Type} [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)]
  {c : α → β → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
  {W : Type} [AddCommGroup W] [Module ℂ W]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Fintype β] [LinearOrder β]

theorem GlobalTheory.CellScalarTwo.det_relProj (g : ∀ j, (Σ i, c i j) ≃ m' j) (s : β → kˣ) (x : Levi k m')
    (hx : ∀ j, x j = GeneralLinearGroup.scalar _ (s j)) (h : x ∈ relParab k g) (j : β) (i : α) :
    GeneralLinearGroup.det (relProj k g ⟨x, h⟩ j i) = s j ^ Fintype.card (c i j) := by sorry
