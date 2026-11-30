-- Prove2me | Theorems.hex_fe.hex_05.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_pp_arith
-- name    : Formalism.MainNotions.N.PlaceLabelTeichmuller.pp_arith
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:32:21.170341+00:00
-- url     : https://prove2.me/theorems/fe059cbf-fbe0-5366-a047-246c517c3efb
-- title:
--   Place Label Teichmuller: pp arith
-- statement:
--   The Place Label Teichmuller construction uses the pp arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L535-L563
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L535-L563

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial

theorem Formalism.MainNotions.N.PlaceLabelTeichmuller.pp_arith (l n : ℕ) (hl : l.Prime) (hn : 0 < n) :
    l ^ n.factorization l * (((l ^ n.factorization l : ℕ) : ZMod (n / l ^ n.factorization l))⁻¹).val ≡
      (ordProj[l] n) ^ Nat.totient (ordCompl[l] n) [MOD n] := by sorry
