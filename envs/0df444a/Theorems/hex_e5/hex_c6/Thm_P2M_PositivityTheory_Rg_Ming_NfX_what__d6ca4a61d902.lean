-- Prove2me | Theorems.hex_e5.hex_c6.Thm_P2M_PositivityTheory_Rg_Ming_NfX_what__d6ca4a61d902
-- name    : P2M_PositivityTheory_Rg_Ming_NfX_what__d6ca4a61d902
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:56:31.598883+00:00
-- url     : https://prove2.me/theorems/e5c68adb-4a34-5bb1-8502-7697e94ffa74
-- title:
--   P2 M Positivity Theory Rg Ming Nf X what  d6ca4a61d902: P2 M Positivity Theory Rg Ming Nf X what  d6ca4a61d902
-- statement:
--   The P2 M Positivity Theory Rg Ming Nf X what  d6ca4a61d902 construction uses the P2 M Positivity Theory Rg Ming Nf X what  d6ca4a61d902 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ExtBasis.lean#L59-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ExtBasis.lean#L59-L76

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_3d.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ExtBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.NfX

theorem P2M_PositivityTheory_Rg_Ming_NfX_what__d6ca4a61d902 {k : Type*} [Field k] {n r j : ℕ} (hj : j ≤ n) (y : Matrix (Fin n) (Fin r) k) (hy : y.rank ≤ j)
    (hc : LinearMap.range (E k n n j).mulVecLin ≤ LinearMap.range y.mulVecLin) : E k n n j * y = y := by sorry

alias «PositivityTheory».«Rg».«Ming».«NfX».«what₂» := P2M_PositivityTheory_Rg_Ming_NfX_what__d6ca4a61d902
