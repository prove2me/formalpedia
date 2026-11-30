-- Prove2me | Theorems.hex_ee.hex_17.Thm_Formalism_MainNotions_N_Ln34_MLG_serMul_eq_sum
-- name    : Formalism.MainNotions.N.Ln34.MLG.serMul_eq_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:50:16.245218+00:00
-- url     : https://prove2.me/theorems/ee175b18-dbf8-5d14-b158-2fb3c8fc0923
-- title:
--   MLG: ser Mul eq sum
-- statement:
--   The MLG construction uses the ser Mul eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelLPfG.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelLPfG.lean#L13-L23

import Definitions.hex_02.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfF
import Definitions.hex_97.hex_7b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfG
import Theorems.hex_31.hex_7f.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_serMul_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MLG
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {LL V' : Type} [Field LL] [AddCommGroup V'] [Module LL V']

theorem Formalism.MainNotions.N.Ln34.MLG.serMul_eq_sum (P : PowerSeries LL) {F : ℤ → V'} {m₀ : ℤ} (hF : Bdd F m₀) (i : ℤ) (M : ℕ)
    (hM : (i - m₀).toNat + 1 ≤ M) :
    serMul P F i = ∑ k ∈ Finset.range M, PowerSeries.coeff k P • F (i - k) := by sorry
