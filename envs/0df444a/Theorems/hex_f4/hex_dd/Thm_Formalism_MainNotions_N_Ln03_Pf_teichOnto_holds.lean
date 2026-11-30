-- Prove2me | Theorems.hex_f4.hex_dd.Thm_Formalism_MainNotions_N_Ln03_Pf_teichOnto_holds
-- name    : Formalism.MainNotions.N.Ln03.Pf.teichOnto_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:26:41.493807+00:00
-- url     : https://prove2.me/theorems/f4dd5c2d-5e99-5e94-85e5-e62082b60707
-- title:
--   Pf: teich Onto holds
-- statement:
--   The Pf construction uses the teich Onto holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfTeichOnto.lean#L19-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfTeichOnto.lean#L19-L51

import Definitions.hex_7f.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_TeichOnto
import Mathlib.NumberTheory.Padics.Hensel
import Definitions.hex_6b.hex_44.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfTeichOnto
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
open Formalism.MainNotions.N.Ln03 Polynomial

theorem Formalism.MainNotions.N.Ln03.Pf.teichOnto_holds (p : ℕ) [Fact p.Prime] : TeichOnto p := by sorry
