-- Prove2me | Theorems.hex_e9.hex_f8.Thm_PIW_FdPA_chartNorm_nonneg
-- name    : PIW.FdPA.chartNorm_nonneg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T05:47:27.652877+00:00
-- url     : https://prove2.me/theorems/e9f897f0-3d25-4a03-abe3-7a5ef70343de
-- title:
--   Fd PA: chart Norm nonneg
-- statement:
--   The Fd PA construction uses the chart Norm nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/FundamentalDomainExtension/PointAssembly/Frames.lean#L141-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/FundamentalDomainExtension/PointAssembly/Frames.lean#L141-L148

import Definitions.hex_13.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_PointAssembly_ZnNonneg
import Definitions.hex_f4.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_PointAssembly_Frames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PIW PIW.FdPA
open ReciprocityTheory.ChartRestriction.G.FD NumberField Complex Metric
open scoped ComplexConjugate
noncomputable section

theorem PIW.FdPA.chartNorm_nonneg {E : Type} [Field E] [NumberField E] [IsCMField E] : ZnNonneg E := by sorry
