-- Prove2me | Theorems.hex_ea.hex_f6.Thm_Formalism_MainNotions_BridgeLemma_epsilon_small_bounds
-- name    : Formalism.MainNotions.BridgeLemma.epsilon_small_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:02:52.22297+00:00
-- url     : https://prove2.me/theorems/eaf629a7-b20d-4b04-8065-fe7b0cffb3f6
-- title:
--   Bridge Lemma: epsilon small bounds
-- statement:
--   The Bridge Lemma construction uses the epsilon small bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L671-L683
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L671-L683

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.HermitianLatticeCounting.S7 (Ydat epsN)

theorem Formalism.MainNotions.BridgeLemma.epsilon_small_bounds {cε : ℝ} (hcε : 0 < cε) (hcε2 : cε ≤ 1 / 2) {n f : ℕ} (hn : 1 ≤ n) (hf : 1 ≤ f) :
    0 < epsN cε n f ∧ 2 * (n : ℝ) ^ 2 * epsN cε n f ≤ 1 := by sorry
