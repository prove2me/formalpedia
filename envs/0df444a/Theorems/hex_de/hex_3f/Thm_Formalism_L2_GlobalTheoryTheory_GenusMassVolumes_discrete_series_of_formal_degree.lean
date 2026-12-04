-- Prove2me | Theorems.hex_de.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_discrete_series_of_formal_degree
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.discrete_series_of_formal_degree
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:03:00.840807+00:00
-- url     : https://prove2.me/theorems/de3f2244-0e08-5c37-a441-9c44fee583e9
-- title:
--   Genus Mass Volumes: discrete series of formal degree
-- statement:
--   The Genus Mass Volumes construction uses the discrete series of formal degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/DiscreteSeriesOfFormalDegree.lean#L198-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/DiscreteSeriesOfFormalDegree.lean#L198-L203

import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_9c.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeUnderScaleOfGeneral
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_dd.hex_83.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MassUpperBoundClosed
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.discrete_series_of_formal_degree {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (hHC : Formalism.MainNotions.flipTwoThree.fam0 Fm HCFormalDegree)
    (hW : Formalism.MainNotions.DiscreteSeriesWeylDimension.WeylForK) (hL : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne)
    (hE : Formalism.MainNotions.DiscreteSeriesWeylDimension.DiscreteSeriesExists) : Formalism.MainNotions.flipTwoThree.fam0 Fm Formalism.MainNotions.StandardLattice.SigmaDegreeTwoSidedBoundOfGap := by sorry
