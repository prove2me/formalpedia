-- Prove2me | Theorems.hex_eb.hex_3f.Thm_Formalism_MainNotions_Inhab_tieHyp_sameButT
-- name    : Formalism.MainNotions.Inhab.tieHyp_sameButT
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:01:02.370971+00:00
-- url     : https://prove2.me/theorems/eb3f09f8-9295-5850-a6a9-edeb8867ecff
-- title:
--   Inhab: tie Hyp same But T
-- statement:
--   The Inhab construction uses the tie Hyp same But T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesAsm.lean#L178-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesAsm.lean#L178-L190

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_31.hex_01.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.Inhab.tieHyp_sameButT {D D' : D7} {gatT : GatTies D} {gatT' : GatTies D'} {L0 : SizeData₂ D} {L0' : SizeData₂ D'}
    {kapI : KapI} {ep : ℕ → ℕ} (H : TieHyp gatT L0 kapI ep) (H' : TieHyp gatT' L0' kapI ep) (K : G.Consts) (Cr : ℝ)
    (Λ : LatIn D) (Λ' : LatIn D') (hA : allOf (instW L0 kapI ep) = allOf (instW L0' kapI ep)) :
    (∀ (t : D.host.TT) (t' : D'.host.TT), (t : D.R.A).val = (t' : D'.R.A).val →
      ∀ j p e, (H.L K Cr Λ).wPart j t p e = (H'.L K Cr Λ').wPart j t' p e) ∧
    ∀ p : ℕ, p.Prime → gainTot (H.L K Cr Λ) p = gainTot (H'.L K Cr Λ') p ∧ ioTot (H.L K Cr Λ) p = ioTot (H'.L K Cr Λ') p ∧
      ((p : ℝ) ≤ L0'.sc.X'' D'.R.n → TTwVals (H.L K Cr Λ) p = TTwVals (H'.L K Cr Λ') p) := by sorry
