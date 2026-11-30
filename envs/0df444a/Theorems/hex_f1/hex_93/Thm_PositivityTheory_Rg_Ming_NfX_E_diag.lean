-- Prove2me | Theorems.hex_f1.hex_93.Thm_PositivityTheory_Rg_Ming_NfX_E_diag
-- name    : PositivityTheory.Rg.Ming.NfX.E_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:56:30.073136+00:00
-- url     : https://prove2.me/theorems/f193d6da-6bd8-5f59-9b9a-6d775051b462
-- title:
--   Nf X: E diag
-- statement:
--   The Nf X construction uses the E diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ExtBasis.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ExtBasis.lean#L37-L44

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

theorem PositivityTheory.Rg.Ming.NfX.E_diag {R : Type*} [Semiring R] {a j : ℕ} :
    E R a a j = diagonal fun i : Fin a => if (i : ℕ) < j then 1 else 0 := by sorry
