-- Prove2me | Theorems.hex_f3.hex_e8.Thm_Formalism_L2_DIV_pb_pairB_osmul_right
-- name    : Formalism.L2.DIV.pb_pairB_osmul_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:43:18.423722+00:00
-- url     : https://prove2.me/theorems/f3e8eaa2-2192-5782-af92-c607ccdc2a8d
-- title:
--   DIV: pb pair B osmul right
-- statement:
--   The DIV construction uses the pb pair B osmul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairBDual.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairBDual.lean#L97-L99

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_07.hex_55.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairBDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.DIV.pb_pairB_osmul_right (lam : ι → DomWeight n) (t : 𝓞 K) (x y : MvPolynomial (ι × Fin n × Fin n) K) :
    pairB lam x (t • y) = t • pairB lam x y := by sorry
