-- Prove2me | Theorems.hex_e6.hex_58.Thm_Formalism_MainNotions_Gaps_T0_idx_bound
-- name    : Formalism.MainNotions.Gaps.T0.idx_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:00:45.143265+00:00
-- url     : https://prove2.me/theorems/e65853cd-26cb-5ded-9424-758605126a87
-- title:
--   T0: idx bound
-- statement:
--   The T0 construction uses the idx bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/QlenEqZeroOfLe.lean#L77-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/QlenEqZeroOfLe.lean#L77-L121

import Definitions.hex_76.hex_56.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SUnitsEulerDifference
import Definitions.hex_53.hex_d9.Def_Formalism_FilteredPoleLength_LocalDescentLevels_LocalStepClosed
import Definitions.hex_7d.hex_54.Def_Formalism_FilteredPoleLength_LocalDescentLevels_LocalStepDescent
import Definitions.hex_52.hex_d8.Def_Formalism_LogFactorialIndices_LogProductFormula
import Definitions.hex_a9.hex_ae.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_QlenEqZeroOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.T0.idx_bound (large₂ : SizeData₂ D) (X : PJ D B P j) (H : KHyp) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (T : ℕ)
    (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ) (la : HeightOneSpectrum (𝓞 B.KO)) (e : ℕ)
    (hH1 : H1 large₂ X H S wL nus) (hT : 1 ≤ T) (hcc : 0 ≤ cc D large₂ H.Cc H.Ac H.CRc wL)
    (hTe : (T : ℝ) * nus la ≤ (e : ℝ)) (L : LocDat X ka la) (hOk : L.Ok S wL wF T e)
    (U : Submodule (X.Kl la) ↥(WL X ka la)) :
    (Formalism.LatticeIndexTer.idx (X.Ol la) ↥(WL X ka la) (MW X ka la ⊓ U.restrictScalars (X.Ol la))
              (ThW X S ka wL wF T la ⊓ U.restrictScalars (X.Ol la)) : ℝ) ≤
      (e : ℝ) * (finrank (X.Kl la) U : ℝ) + L.err T (cc D large₂ H.Cc H.Ac H.CRc wL) := by sorry
