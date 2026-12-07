-- Prove2me | Theorems.hex_fa.hex_8b.Thm_GlobalTheory_CompanionTheory_ParCocompact_Centralizer_exists_mem_ratPts
-- name    : GlobalTheory.CompanionTheory.ParCocompact.Centralizer.exists_mem_ratPts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:31:40.369131+00:00
-- url     : https://prove2.me/theorems/fa8b0fca-fcc4-5ad1-88c3-0edafa94fa6a
-- title:
--   Centralizer: exists mem rat Pts
-- statement:
--   The Centralizer construction uses the exists mem rat Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutantClosedSubgroupCompactQuotient.lean#L312-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutantClosedSubgroupCompactQuotient.lean#L312-L336

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_0c.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CvecSurjective
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_cb.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutantClosedSubgroupCompactQuotient
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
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
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParCocompact GlobalTheory.CompanionTheory.ParCocompact.Centralizer
open GroundTheory.Automorphic GroundTheory.Automorphic.Anisotropic
variable {K E : Type} [Field K] [NumberField K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)
local notation "𝒩'" => Fintype.card (ι × Fin (Module.finrank K E))
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

theorem GlobalTheory.CompanionTheory.ParCocompact.Centralizer.exists_mem_ratPts {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {m : GL (Fin n) (F ⊗[F] E)}
    (hm : m ∈ unitaryPoints F E J F) :
    ∃ δ ∈ ratPts (conj F E).toAlgHom J,
      matHom (AF F) (conj F E).toAlgHom J δ = diagGL (Algebra.ofId F (AF F)) m := by sorry
