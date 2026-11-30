-- Prove2me | Theorems.hex_fa.hex_32.Thm_Formalism_MainNotions_N_Ln34_framepf_serMul_congr
-- name    : Formalism.MainNotions.N.Ln34.framepf_serMul_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:28:46.724558+00:00
-- url     : https://prove2.me/theorems/fa32926b-941e-5b20-8c69-29b09627bdaa
-- title:
--   Ln34: framepf ser Mul congr
-- statement:
--   The Ln34 construction uses the framepf ser Mul congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfLocC.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfLocC.lean#L46-L53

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

theorem Formalism.MainNotions.N.Ln34.framepf_serMul_congr (g : PowerSeries LL) (m : ℕ) (hg : ∀ j < m, PowerSeries.coeff j g = 0)
    (f f' : ℤ → V) (R : ℤ) (h : ∀ i < R, f i = f' i) (i : ℤ) (hi : i < R + m) :
    serMul g f i = serMul g f' i := by sorry
