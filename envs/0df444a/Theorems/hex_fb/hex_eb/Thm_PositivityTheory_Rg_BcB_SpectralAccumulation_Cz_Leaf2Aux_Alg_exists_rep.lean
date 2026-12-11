-- Prove2me | Theorems.hex_fb.hex_eb.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Alg_exists_rep
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg.exists_rep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:59:53.068008+00:00
-- url     : https://prove2.me/theorems/fbeb12e1-174f-56d4-9d0e-a3b3def39479
-- title:
--   Alg: exists rep
-- statement:
--   The Alg construction uses the exists rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/CptRepMemTypePart.lean#L30-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/CptRepMemTypePart.lean#L30-L63

import Definitions.hex_c8.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_GrowPHolds
import Definitions.hex_91.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PrHolds
import Definitions.hex_f5.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_CptRepMemTypePart
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_9c.hex_7a.Thm_GlobalTheory_BesselCompare_exists_rep
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_a1.hex_b5.Thm_GlobalTheory_InducedPBW_exists_rep
import Theorems.hex_f1.hex_a0.Thm_GlobalTheory_OscGauss_exists_rep
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_7e.hex_c4.Thm_GlobalTheory_TotalFamilyRep_exists_rep
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory ComplexConjugate
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CapOrth GlobalTheory.LevelTypeProj GlobalTheory.PRep
  GlobalTheory.CuspRep.LocEx PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PrAdm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
variable {W : Submodule ℂ (Sm E N)} (h : ∀ φ ∈ W, MemL2Quotient (latticeGL E N) (Measure.haar : Measure (GA E N)) φ.1)

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg.exists_rep (hinj : ∀ x ∈ W, cls h x = 0 → x = 0) (S : Submodule ℂ (Sm E N)) [FiniteDimensional ℂ S]
    (hS : S ≤ W) (f : Sm E N → ℂ) (hadd : ∀ x ∈ S, ∀ y ∈ S, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℂ), ∀ x ∈ S, f (c • x) = conj c * f x) :
    ∃ a ∈ S, ∀ u ∈ S, f u = inner ℂ (cls h u) (cls h a) := by sorry
