-- Prove2me | Theorems.hex_f6.hex_f7.Thm_PositivityTheory_Rg_BcB_F_Inert_WittBasisGramMatrix_gram_bM
-- name    : PositivityTheory.Rg.BcB.F.Inert.WittBasisGramMatrix.gram_bM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:18:08.494892+00:00
-- url     : https://prove2.me/theorems/f6f7c579-1e69-571c-bcc1-5951b3450ee5
-- title:
--   Witt Basis Gram Matrix: gram b M
-- statement:
--   The Witt Basis Gram Matrix construction uses the gram b M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertFrames/AntiJMulSelf.lean#L47-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertFrames/AntiJMulSelf.lean#L47-L76

import Definitions.hex_08.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameInert
import Definitions.hex_64.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneUnitHilbertNinety
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_a0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralElementCharPolyNonsplit
import Definitions.hex_6d.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertFrames_AntiJMulSelf
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Inert PositivityTheory.Rg.BcB.F.Inert.WittBasisGramMatrix
variable {R : Type} [CommRing R]

theorem PositivityTheory.Rg.BcB.F.Inert.WittBasisGramMatrix.gram_bM {n : ℕ} (σ : R →+* R) (d₁ d₂ : Fin n → R)
    (P1 : ∀ j, j ≠ Fin.rev j → σ (d₁ j) * d₁ j + σ (d₂ (Fin.rev j)) * d₂ (Fin.rev j) = 0)
    (P2 : ∀ j, j ≠ Fin.rev j → σ (d₁ j) * d₂ j + σ (d₂ (Fin.rev j)) * d₁ (Fin.rev j) = 1)
    (P3 : ∀ j, j = Fin.rev j → d₂ j = 0 ∧ σ (d₁ j) * d₁ j = 1) (j k : Fin n) :
    (((bM d₁ d₂).map σ)ᵀ * bM d₁ d₂) j k = if j = Fin.rev k then 1 else 0 := by sorry
