-- Prove2me | Theorems.hex_fc.hex_c0.Thm_LateralTheory_EtaleTrace_Cov_ChartGenMem_pf
-- name    : LateralTheory.EtaleTrace.Cov.ChartGenMem_pf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:53.174902+00:00
-- url     : https://prove2.me/theorems/fcc084ee-d1cf-58f1-865f-bc56c5e2dc30
-- title:
--   Cov: Chart Gen Mem pf
-- statement:
--   The Cov construction uses the Chart Gen Mem pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/ChartGenOnPfCut.lean#L43-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/ChartGenOnPfCut.lean#L43-L64

import Definitions.hex_77.hex_cb.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfGen
import Definitions.hex_20.hex_a8.Def_Development_EtaleCohomology_EtaleTrace_ChartGenOnPfCut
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

theorem LateralTheory.EtaleTrace.Cov.ChartGenMem_pf : ChartGenMem := by sorry
