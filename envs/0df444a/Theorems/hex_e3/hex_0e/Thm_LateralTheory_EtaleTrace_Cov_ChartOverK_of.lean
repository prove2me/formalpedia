-- Prove2me | Theorems.hex_e3.hex_0e.Thm_LateralTheory_EtaleTrace_Cov_ChartOverK_of
-- name    : LateralTheory.EtaleTrace.Cov.ChartOverK_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:58:32.339043+00:00
-- url     : https://prove2.me/theorems/e30ef922-4c79-5017-987c-d91c780957e2
-- title:
--   Cov: Chart Over K of
-- statement:
--   The Cov construction uses the Chart Over K of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/ChartOverKPf.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/ChartOverKPf.lean#L60-L70

import Definitions.hex_77.hex_cb.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfGen
import Definitions.hex_10.hex_01.Def_Development_EtaleCohomology_EtaleTrace_ChartOverKPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov

theorem LateralTheory.EtaleTrace.Cov.ChartOverK_of : ChartOverK := by sorry
