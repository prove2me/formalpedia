-- Prove2me | Theorems.hex_fe.hex_b4.Thm_Formalism_L2_Col_brp_act_inv_mem
-- name    : Formalism.L2.Col.brp_act_inv_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:51:42.276265+00:00
-- url     : https://prove2.me/theorems/feb4ec76-4221-5855-a58a-aa90e8ef6146
-- title:
--   Col: brp act inv mem
-- statement:
--   The Col construction uses the brp act inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpColLatOneSpan.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpColLatOneSpan.lean#L55-L66

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_45.hex_e0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ImageLcv
import Definitions.hex_94.hex_8d.Def_Formalism_LocalToGlobal_Columns_BrpColLatOneSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HN Formalism.HermitianLatticesTheory
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}

theorem Formalism.L2.Col.brp_act_inv_mem (lam : DomWeight n) (B : GL (Fin n) K) (y : Pol K Unit n)
    (hy : actP (oneW lam) (fun _ => B) y ∈ VV K (oneW lam)) : y ∈ VV K (oneW lam) := by sorry
