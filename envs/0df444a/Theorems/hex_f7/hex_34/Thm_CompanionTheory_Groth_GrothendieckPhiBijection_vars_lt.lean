-- Prove2me | Theorems.hex_f7.hex_34.Thm_CompanionTheory_Groth_GrothendieckPhiBijection_vars_lt
-- name    : CompanionTheory.Groth.GrothendieckPhiBijection.vars_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:33:00.207489+00:00
-- url     : https://prove2.me/theorems/f73425d6-a135-5736-bcdf-be407d7d4d52
-- title:
--   Grothendieck Phi Bijection: vars lt
-- statement:
--   The Grothendieck Phi Bijection construction uses the vars lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/PhiZAux.lean#L193-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/PhiZAux.lean#L193-L206

import Mathlib
import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_34.hex_e5.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_BernsteinZelevinsky_TopAdm
import Definitions.hex_d8.hex_5c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CuspidalTwistInjectiveImports
import Definitions.hex_b5.hex_65.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContragredientProductIrreducibleImports
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_44.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductWordInShuffleStatement
import Definitions.hex_65.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_WordOccursOfSubquotientImports
import Definitions.hex_6e.hex_99.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_PhiZAux
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open CompanionTheory CompanionTheory.Groth CompanionTheory.Groth.GrothendieckPhiBijection
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem CompanionTheory.Groth.GrothendieckPhiBijection.vars_lt (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) {Δ : Segment k} (p : MvPolynomial (Segment k) ℤ)
    (hp : ∀ s ∈ p.support, msupp (Finsupp.toMultiset s) = Δ.ms) :
    ∀ t ∈ (p - MvPolynomial.monomial (Finsupp.single Δ 1) (p.coeff (Finsupp.single Δ 1))).vars, t.len < Δ.len := by sorry
