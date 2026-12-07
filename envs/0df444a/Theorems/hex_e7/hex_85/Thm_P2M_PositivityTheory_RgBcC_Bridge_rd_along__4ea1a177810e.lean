-- Prove2me | Theorems.hex_e7.hex_85.Thm_P2M_PositivityTheory_RgBcC_Bridge_rd_along__4ea1a177810e
-- name    : P2M_PositivityTheory_RgBcC_Bridge_rd_along__4ea1a177810e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:24:17.669633+00:00
-- url     : https://prove2.me/theorems/e785298d-7844-5e27-866e-06c4bc823a34
-- title:
--   P2 M Positivity Theory Rg Bc C Bridge rd along  4ea1a177810e: P2 M Positivity Theory Rg Bc C Bridge rd along  4ea1a177810e
-- statement:
--   The P2 M Positivity Theory Rg Bc C Bridge rd along  4ea1a177810e construction uses the P2 M Positivity Theory Rg Bc C Bridge rd along  4ea1a177810e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/InfinitesimalCharacterGL/PChart.lean#L126-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/InfinitesimalCharacterGL/PChart.lean#L126-L130

import Definitions.hex_19.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_NatDegreeDefectGelf
import Definitions.hex_d3.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirSignatureMemCenter
import Definitions.hex_79.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MapSingleAtEmb
import Mathlib
import Definitions.hex_a6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterThetaInvariantExponent
import Definitions.hex_11.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_PChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep Polynomial Finset
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Bridge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem P2M_PositivityTheory_RgBcC_Bridge_rd_along__4ea1a177810e (w : InfinitePlace E) (g : GA E a) (φ : Sm E a) (i j : Fin a) (z : ℂ)
    {x : Matrix (Fin a) (Fin a) ℂ} (hx : x ∈ PositivityTheory.RgBcC.GLs a) :
    PositivityTheory.RgBcC.Rd (Matrix.single i j z) (along w g φ.1) x = along w g (lieS E a i j (atEmb w.embedding z) φ).1 x := by sorry

alias «PositivityTheory».«RgBcC».«Bridge».«rd_along'» := P2M_PositivityTheory_RgBcC_Bridge_rd_along__4ea1a177810e
