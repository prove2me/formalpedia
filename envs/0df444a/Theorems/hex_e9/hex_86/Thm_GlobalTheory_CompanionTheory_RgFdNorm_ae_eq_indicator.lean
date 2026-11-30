-- Prove2me | Theorems.hex_e9.hex_86.Thm_GlobalTheory_CompanionTheory_RgFdNorm_ae_eq_indicator
-- name    : GlobalTheory.CompanionTheory.RgFdNorm.ae_eq_indicator
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T17:12:11.728139+00:00
-- url     : https://prove2.me/theorems/e986a05e-af44-56c8-b1fc-11186af1b774
-- title:
--   Rg Fd Norm: ae eq indicator
-- statement:
--   The Rg Fd Norm construction uses the ae eq indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormInductionOfEstimates.lean#L157-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormInductionOfEstimates.lean#L157-L180

import Mathlib
import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_49.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaar
import Definitions.hex_9d.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdConsA
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_08.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInductionOfEstimates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace ENNReal ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgFdNorm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgFd
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgFdNorm.ae_eq_indicator (hP : HsPol) (hM : PhiMul) (hK : KNull) {ε : Fin n → Bool} {lam : Fin n → ℝ}
    (hlam : IsHCParam lam) (T : KType ε (lowK ε lam)) (TD : KType ε (Dvec n)) (μ : Fin n → ℤ) :
    (fun z : UJ ε × (KG ε × KG ε) => ENNReal.ofReal (hI T μ (pP (toM z.1)) z.2)) =ᵐ[PP ε]
      ({z : UJ ε × (KG ε × KG ε) | 0 < hI TD (Dz n) (pP (toM z.1)) z.2}).indicator
        (fun z => ENNReal.ofReal (hI T μ (pP (toM z.1)) z.2)) := by sorry
