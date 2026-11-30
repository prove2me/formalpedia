-- Prove2me | Theorems.hex_e8.hex_8b.Thm_Formalism_MainNotions_DIV_HookProducts_HookProductWeightBounds_FInert_le
-- name    : Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds.FInert_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:18:34.484231+00:00
-- url     : https://prove2.me/theorems/e88bdfcb-8f96-504c-8b51-7a846d9b92db
-- title:
--   Hook Product Weight Bounds: FInert le
-- statement:
--   The Hook Product Weight Bounds construction uses the FInert le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/LwPNonneg.lean#L86-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/LwPNonneg.lean#L86-L153

import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_43.hex_3d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_CardLiftsEq
import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.DIV.Proofs.HHParts
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds.FInert_le (j : ℕ) (W : ℝ) (hW0 : 0 ≤ W) (hW : ∀ τ, 0 ≤ wj D j τ ∧ wj D j τ ≤ W) (hk : 1 ≤ (D.R.k : ℝ))
    (hf : (D.R.f : ℝ) ≤ Formalism.MainNotions.DIV.Proofs.szPol L) (p : ℕ) (hp : p.Prime) :
    FInert D j p ≤ 4 * Formalism.MainNotions.DIV.Proofs.szPol L * ((D.R.k : ℝ) - 1) * W / p := by sorry
