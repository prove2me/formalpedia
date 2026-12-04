-- Prove2me | Theorems.hex_f2.hex_4e.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_sum_gram
-- name    : Formalism.L2.SG.Pf.Carrier.DFrameAtPf.sum_gram
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:37:39.644855+00:00
-- url     : https://prove2.me/theorems/f24e3ce2-6ed7-569e-9783-a2dea4d14c6d
-- title:
--   DFrame At Pf: sum gram
-- statement:
--   The DFrame At Pf construction uses the sum gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DFrameAtPfB.lean#L104-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DFrameAtPfB.lean#L104-L124

import Mathlib
import Definitions.hex_15.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DFrameAtPfA
import Definitions.hex_38.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DFrameAtPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.DFrameAtPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.PtRepPf
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ}

theorem Formalism.L2.SG.Pf.Carrier.DFrameAtPf.sum_gram (v : Fin (r + 1) → Fin n → ℂ) (t : ℂ)
    (hv : ∀ b c, hJ ε (v b) (v c) = if b = Fin.last r ∧ c = Fin.last r then t else 0) (p q : Fin (r + 1) → ℂ) :
    hJ ε (∑ b, p b • v b) (∑ c, q c • v c) = star (p (Fin.last r)) * q (Fin.last r) * t := by sorry
