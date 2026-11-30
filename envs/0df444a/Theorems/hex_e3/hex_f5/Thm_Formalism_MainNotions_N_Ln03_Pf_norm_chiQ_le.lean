-- Prove2me | Theorems.hex_e3.hex_f5.Thm_Formalism_MainNotions_N_Ln03_Pf_norm_chiQ_le
-- name    : Formalism.MainNotions.N.Ln03.Pf.norm_chiQ_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:23:55.350007+00:00
-- url     : https://prove2.me/theorems/e3f5d43d-9214-5bf3-94df-5fd64efdb43a
-- title:
--   Pf: norm chi Q le
-- statement:
--   The Pf construction uses the norm chi Q le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfUTieRec.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfUTieRec.lean#L23-L32

import Definitions.hex_7f.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_TeichOnto
import Definitions.hex_ad.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfUTieRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Module IsLocalRing Formalism.MainNotions.N.Ln03
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.N.Ln03.Pf.norm_chiQ_le (P : LocPrime l) (g : GQ l) : ‖((P.χQ g : ℚ_[l]ˣ) : ℚ_[l])‖ ≤ 1 := by sorry
