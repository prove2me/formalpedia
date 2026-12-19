-- Prove2me | Theorems.hex_e4.hex_5e.Thm_P2M_UpperTheory_TNZ_ProductIrreducible__isIrreducible_multiProd_stdBlocks_of_ne_on_units_23e06a18d0df
-- name    : P2M_UpperTheory_TNZ_ProductIrreducible__isIrreducible_multiProd_stdBlocks_of_ne_on_units_23e06a18d0df
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:44:00.076481+00:00
-- url     : https://prove2.me/theorems/e45e5402-fa38-5592-b11f-b85020c805e6
-- title:
--   P2 M Upper Theory TNZ Product Irreducible  is Irreducible multi Prod std Blocks of ne on units 23e06a18d0df: P2 M Upper Theory TNZ Product Irreducible  is Irreducible multi Prod std Blocks of ne on un
-- statement:
--   The P2 M Upper Theory TNZ Product Irreducible  is Irreducible multi Prod std Blocks of ne on units 23e06a18d0df construction uses the P2 M Upper Theory TNZ Product Irreducible  is Irreducible multi Prod std Blocks of ne on units 23e06a18d0df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/TypesNZeroPProdIrr.lean#L15-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/TypesNZeroPProdIrr.lean#L15-L59

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_30.hex_a6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ProductIrreducible2
import Definitions.hex_f9.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_TypesNZeroGDefs
import Definitions.hex_57.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_LitAut
import Definitions.hex_2e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_TypesNZeroPProdIrr
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_70.hex_9a.Thm_UpperTheory_V_Z_Bc_IndWeakQ_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open ValuativeRel Matrix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.ProductIrreducible₂
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_UpperTheory_TNZ_ProductIrreducible__isIrreducible_multiProd_stdBlocks_of_ne_on_units_23e06a18d0df (hL : _root_.GlobalTheory.Mem.LiteralAutomorphy.LitLocAlt) :
    ∀ (s N : ℕ) (d : Fin s → ℕ) (hd : ∑ b, d b = N) (X : Fin s → Type) [∀ b, AddCommGroup (X b)]
      [∀ b, Module ℂ (X b)] (σ : ∀ b, Representation ℂ (GL (Fin (d b)) k) (X b)),
      (∀ b, IsSmooth (σ b)) → (∀ b, (σ b).IsIrreducible) → ∀ η : Fin s → kˣ →* ℂˣ,
      (∀ b c, b ≠ c → ∃ u : kˣ, valuation k (u : k) = 1 ∧ η b u ≠ η c u) →
      ∀ μ : ∀ b, Fin (d b) → kˣ →* ℂˣ,
      (∀ b j, IsSmoothChar (μ b j) ∧ ∀ u : kˣ, valuation k (u : k) = 1 → μ b j u = η b u) →
      (∀ b, IsCuspSupport (σ b) (fun _ => 1) (fun j => detRep (Fin 1) (μ b j))) →
        (multiProd (stdBlocks d hd) σ).IsIrreducible := by sorry

alias «UpperTheory».«TNZ».«ProductIrreducible₂».«isIrreducible_multiProd_stdBlocks_of_ne_on_units» := P2M_UpperTheory_TNZ_ProductIrreducible__isIrreducible_multiProd_stdBlocks_of_ne_on_units_23e06a18d0df
