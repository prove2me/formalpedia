-- Prove2me | Theorems.hex_fb.hex_d3.Thm_P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Grow_bnd_of__0e043f654772
-- name    : P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Grow_bnd_of__0e043f654772
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T05:50:29.451842+00:00
-- url     : https://prove2.me/theorems/fbd3eecf-fb86-5a99-92fb-431dc938c558
-- title:
--   P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Leaf2 Aux Grow bnd of  0e043f654772: P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Leaf2 Aux Grow bnd of  0e043f654772
-- statement:
--   The P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Leaf2 Aux Grow bnd of  0e043f654772 construction uses the P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Leaf2 Aux Grow bnd of  0e043f654772 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/ReLtRho.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/ReLtRho.lean#L54-L62

import Definitions.hex_c8.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_GrowPHolds
import Definitions.hex_0c.hex_1b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SqIntCritOf
import Definitions.hex_d9.hex_a0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_TopNeg
import Definitions.hex_2e.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UniformInitialGrowth_InitBnd
import Definitions.hex_cf.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_DiagonalInfinityValues_InfGLValDiag
import Definitions.hex_9f.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_BoxVolumes_ExistsMeasureLeProd
import Definitions.hex_76.hex_83.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_ReLtRho
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary PositivityTheory.Rg.Rs
open scoped Pointwise ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux
open PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Grow
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Grow_bnd_of__0e043f654772 {φ : Sm E N} (hφ : IsAutForm φ) (hcen : ∀ (t : ℝ) g, φ.1 (splitCentre E N t * g) = φ.1 g)
    (κ : ℕ → ℝ) (hκ : ∀ r, 0 < r → r < N → ∃ p : ℂ[X], p.Monic ∧ An.Kill r φ.1 p ∧
      ∀ z, p.IsRoot z → ‖z‖ < Real.exp (κ r)) : An.Bnd φ.1 κ := by sorry

alias «PositivityTheory».«Rg».«BcB».«SpectralAccumulation».«Cz».«Leaf2Aux».«Grow».«bnd_of'» := P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Grow_bnd_of__0e043f654772
