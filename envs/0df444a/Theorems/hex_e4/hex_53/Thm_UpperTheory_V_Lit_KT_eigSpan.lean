-- Prove2me | Theorems.hex_e4.hex_53.Thm_UpperTheory_V_Lit_KT_eigSpan
-- name    : UpperTheory.V.Lit.KT.eigSpan
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:15:09.169947+00:00
-- url     : https://prove2.me/theorems/e4530425-b0c8-5c14-94e3-c48c0aa8de79
-- title:
--   KT: eig Span
-- statement:
--   The KT construction uses the eig Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/CocycleCoefficients/EigSpan.lean#L222-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/CocycleCoefficients/EigSpan.lean#L222-L226

import Definitions.hex_bf.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SimultaneousEigenvectors_SimEig
import Definitions.hex_6b.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_CoefFieldEq
import Definitions.hex_1e.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_Thorne
import Definitions.hex_25.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Hypotheses2
import Definitions.hex_5a.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_CocycleCoefficients_PetAdj
import Definitions.hex_77.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_CocycleCoefficients_PetHerm
import Definitions.hex_ba.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HeckeEx
import Definitions.hex_f0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_FinDim
import Definitions.hex_bb.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_CocycleCoefficients_EigSpan
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_35.hex_eb.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_eigSpan
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.GalOfCusp GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published.Kato UpperTheory.V.Lit CongruenceSubgroup
open scoped Matrix MatrixGroups ModularForm ComplexConjugate

theorem UpperTheory.V.Lit.KT.eigSpan :
    ∀ (M M' k : ℕ), 0 < M → M' ∣ M → 1 ≤ k → ∀ (χ' : DirichletCharacter ℂ M') (g : CuspForm (Gamma1 M') (k : ℤ)), HasChar k χ' g →
    g ∈ Submodule.span ℂ {h : CuspForm (Gamma1 M') (k : ℤ) | HasChar k χ' h ∧ ∃ b : ℕ → ℂ, ∀ p : ℕ, p.Prime → ¬ p ∣ M → IsEigAt k χ' h p (b p)} := by sorry
