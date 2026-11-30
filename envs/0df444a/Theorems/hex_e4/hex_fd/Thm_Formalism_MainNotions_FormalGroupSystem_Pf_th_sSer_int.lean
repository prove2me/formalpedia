-- Prove2me | Theorems.hex_e4.hex_fd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_sSer_int
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.th_sSer_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:27:26.417803+00:00
-- url     : https://prove2.me/theorems/e4fd5e0a-ad52-59e0-9bb7-3f67a2bc8b67
-- title:
--   Pf: th s Ser int
-- statement:
--   The Pf construction uses the th s Ser int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TripleSumComm.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TripleSumComm.lean#L27-L34

import Definitions.hex_2a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThLinKConst
import Definitions.hex_2a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TripleSumComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lamF altF)
variable {p : ℕ} [hp : Fact p.Prime] {n' r0 r1 : ℕ} {K' : Type} [Field K'] [Algebra (K0 p) K']

theorem Formalism.MainNotions.FormalGroupSystem.Pf.th_sSer_int (R : Subring K') (t : Fin n') (a : Fin r0) (b : Fin r1) : IntR R (sSer p K' t a b) := by sorry
