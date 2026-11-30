-- Prove2me | Theorems.hex_ea.hex_c8.Thm_Formalism_MainNotions_LocalQuadraticParts_sum_between
-- name    : Formalism.MainNotions.LocalQuadraticParts.sum_between
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:25:44.038158+00:00
-- url     : https://prove2.me/theorems/eac84ad6-79b6-5b9e-91ce-12cd7b99cd30
-- title:
--   Local Quadratic Parts: sum between
-- statement:
--   The Local Quadratic Parts construction uses the sum between property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalQuadraticParts.lean#L100-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalQuadraticParts.lean#L100-L122

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_cc.hex_66.Def_Formalism_LocalRingCardinality_DataParamsS
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalQuadraticParts
open Formalism.BasicNotions Formalism.BasicNotions.DV NumberField IsDedekindDomain

theorem Formalism.MainNotions.LocalQuadraticParts.sum_between {ι κ : Type} [Fintype ι] [Finite κ] [Nonempty κ] (f : κ → ι) (a : ι → ℝ) (n : ι → ℝ) (hn : ∀ i, 0 ≤ n i)
    (h0 : ∀ i, (∀ k, f k ≠ i) → n i = 0) (c : ℝ) (hc : 0 ≤ c) :
    c * Real.exp (⨅ k, a (f k)) * ∑ i, n i ≤ ∑ i, c * Real.exp (a i) * n i ∧
    ∑ i, c * Real.exp (a i) * n i ≤ c * Real.exp (⨆ k, a (f k)) * ∑ i, n i := by sorry
