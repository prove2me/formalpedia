-- Prove2me | Theorems.hex_fe.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_heights
-- name    : ReciprocityTheory.ChartRestriction.G.T0.Data.heights
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:18:04.708514+00:00
-- url     : https://prove2.me/theorems/fe6e7775-5467-5667-b23e-3479c2bafdb9
-- title:
--   Data: heights
-- statement:
--   The Data construction uses the heights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/HtMain.lean#L33-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/HtMain.lean#L33-L155

import Definitions.hex_d7.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_GenericSectionOfAxioms
import Definitions.hex_02.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HtArith
import Definitions.hex_61.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_Imports
import Definitions.hex_63.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_UniformizerOfResidueIndep
import Definitions.hex_d7.hex_63.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_GoodPrimesProperties
import Definitions.hex_47.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_NormFactorizationClause
import Definitions.hex_60.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ComponentFormProperties
import Definitions.hex_df.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_IntNsg
import Definitions.hex_ae.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HFour
import Definitions.hex_54.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HeightMinMaxFormula
import Definitions.hex_66.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HSix
import Definitions.hex_b4.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_SumLogHeightUpperBound
import Definitions.hex_95.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HSeven
import Definitions.hex_9c.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_NlNonnegFin
import Definitions.hex_53.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HtMain
import Theorems.hex_2d.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_HeightMinMaxFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
open ReciprocityTheory.ChartRestriction.G.T0.Data
variable (d : Data K ι Ω WT A)
set_option maxHeartbeats 1000000

theorem ReciprocityTheory.ChartRestriction.G.T0.Data.heights (hd : d.AxH 𝒜) (h : d.S1) (hH1 : d.FinitePlaceHyp) (hF1d : d.TrivialPlaceHyp) (hLAM : d.HtLAM)
    (hSup : d.HtSup) (hI2et : d.HeightIntegralEstimateTrivialPlace) (hI2be : d.HeightIntegralBoundEstimate) :
    Formalism.MainNotions.Gaps.HeightData.HtConcl (d.htOf hd h) := by sorry
