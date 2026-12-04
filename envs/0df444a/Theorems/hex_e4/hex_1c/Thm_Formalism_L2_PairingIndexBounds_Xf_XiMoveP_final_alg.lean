-- Prove2me | Theorems.hex_e4.hex_1c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_final_alg
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.final_alg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:33:45.425851+00:00
-- url     : https://prove2.me/theorems/e41c46de-74ae-56de-a326-bc799a68b3ff
-- title:
--   Xi Move P: final alg
-- statement:
--   The Xi Move P construction uses the final alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L1294-L1317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L1294-L1317

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.final_alg {G : Type*} [Fintype G] (P : G → Prop) [DecidablePred P] (S F : G → ℂ) (m Q : ℂ)
    (hQ : Q ≠ 0) (h1 : ∀ y, P y → S y = m) (h0 : ∀ y, ¬ P y → S y = 0) (hs : ∑ y, S y = Q) :
    ((Real.sqrt ((Finset.univ.filter P).card : ℝ) : ℝ) : ℂ)⁻¹ * ∑ y ∈ Finset.univ.filter P, F y =
      ((Real.sqrt ((Finset.univ.filter P).card : ℝ) : ℝ) : ℂ) * (Q⁻¹ * ∑ y, S y * F y) := by sorry
