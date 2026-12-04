-- Prove2me | Theorems.hex_dc.hex_27.Thm_CompanionTheory_Groth_class_of_product_equiv
-- name    : CompanionTheory.Groth.class_of_product_equiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:31:51.532532+00:00
-- url     : https://prove2.me/theorems/dc27877a-befb-5374-9b8e-cb7bba58443e
-- title:
--   Groth: class of product equiv
-- statement:
--   The Groth construction uses the class of product equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/ClassProductIrreducibleFold.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/ClassProductIrreducibleFold.lean#L60-L66

import Mathlib
import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquivStatement
import Definitions.hex_ec.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivProdIrrZero
import Definitions.hex_03.hex_05.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ClassProductIrreducibleFold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
open CompanionTheory CompanionTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem CompanionTheory.Groth.class_of_product_equiv (hM : MulCls k) {r t : ℕ} {U W X : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W]
    [Module ℂ W] [AddCommGroup X] [Module ℂ X] (π₁ : Representation ℂ (GL (Fin r) k) U)
    (π₂ : Representation ℂ (GL (Fin t) k) W) (τ : Representation ℂ (GL (Fin (r + t)) k) X)
    (F : (prod₂ π₁ π₂).Equiv τ) (h₁ : HasFiniteLength π₁) (h₂ : HasFiniteLength π₂) (s₁ : IsSmooth π₁)
    (s₂ : IsSmooth π₂) : HasFiniteLength τ ∧ cl0 τ = mulR (cl0 π₁) (cl0 π₂) := by sorry
