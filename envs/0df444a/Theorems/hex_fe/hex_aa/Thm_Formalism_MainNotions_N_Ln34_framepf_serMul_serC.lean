-- Prove2me | Theorems.hex_fe.hex_aa.Thm_Formalism_MainNotions_N_Ln34_framepf_serMul_serC
-- name    : Formalism.MainNotions.N.Ln34.framepf_serMul_serC
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:28:41.128231+00:00
-- url     : https://prove2.me/theorems/feaa5d96-a240-5c87-95b1-2a6cdeb7a905
-- title:
--   Ln34: framepf ser Mul ser C
-- statement:
--   The Ln34 construction uses the framepf ser Mul ser C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfLocC.lean#L19-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfLocC.lean#L19-L44

import Definitions.hex_99.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPt
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfA
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_e2.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfLocC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {LL V : Type} [Field LL] [AddCommGroup V] [Module LL V]

theorem Formalism.MainNotions.N.Ln34.framepf_serMul_serC (g f : PowerSeries LL) (d : V) (i : ℤ) :
    serMul g (serC f d) i = serC (g * f) d i := by sorry
