-- Prove2me | Theorems.hex_dc.hex_a4.Thm_Formalism_G0_DetDividesP_det_Tm_ne_zero
-- name    : Formalism.G0.DetDividesP.det_Tm_ne_zero
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:39:49.318838+00:00
-- url     : https://prove2.me/theorems/dca4963a-7ef4-48f0-b5b1-c0f4a202381a
-- title:
--   Det Divides P: det Tm ne zero
-- statement:
--   The Det Divides P construction uses the det Tm ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/DetDivides.lean#L375-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/DetDivides.lean#L375-L379

import Definitions.hex_f5.hex_e3.Def_Formalism_SubspaceCounting_StatementW
import Definitions.hex_7f.hex_20.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_DetDivides
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.G0 Formalism.G0.DetDividesP
open Formalism.G0 MvPolynomial
variable {K ι : Type} [Field K] [DecidableEq ι] {r : ℕ}

theorem Formalism.G0.DetDividesP.det_Tm_ne_zero (A : Fin r → ι) (hA : Function.Injective A) : (Tm K A).det ≠ 0 := by sorry
