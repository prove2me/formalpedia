-- Prove2me | Theorems.hex_ec.hex_34.Thm_Formalism_L2_Host_split_prime_mod_divisor_eq_one
-- name    : Formalism.L2.Host.split_prime_mod_divisor_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:43:22.600195+00:00
-- url     : https://prove2.me/theorems/ec348806-53c6-588f-9125-512f3523779c
-- title:
--   Host: split prime mod divisor eq one
-- statement:
--   The Host construction uses the split prime mod divisor eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/LeastSplitAuxiliaryPrimeThetaChainSpec.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/LeastSplitAuxiliaryPrimeThetaChainSpec.lean#L24-L27

import Definitions.hex_df.hex_b1.Def_Formalism_LocalToGlobal_UnitaryNorms_ArtGCut
import Definitions.hex_f8.hex_f1.Def_Formalism_LocalToGlobal_UnitaryNorms_JointCut
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions
variable (D : D7)

theorem Formalism.L2.Host.split_prime_mod_divisor_eq_one {m : ℕ} (hm : m ∣ AbsolutelyIrreducibleSpan.rPr D * LevelStarExponents.condE D) (h2 : 2 ≤ m) : AbsolutelyIrreducibleSpan.q0 D % m = 1 := by sorry
