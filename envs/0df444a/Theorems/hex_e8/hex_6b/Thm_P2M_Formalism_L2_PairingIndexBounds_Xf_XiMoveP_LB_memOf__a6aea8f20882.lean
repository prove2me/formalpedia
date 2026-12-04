-- Prove2me | Theorems.hex_e8.hex_6b.Thm_P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_memOf__a6aea8f20882
-- name    : P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_memOf__a6aea8f20882
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:38.834736+00:00
-- url     : https://prove2.me/theorems/e86ba970-7401-5ed7-a8f0-29600af8b5fa
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P LB mem Of  a6aea8f20882: P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P LB mem Of  a6aea8f20882
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P LB mem Of  a6aea8f20882 construction uses the P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P LB mem Of  a6aea8f20882 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L728-L731
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L728-L731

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
variable {N N' : ℕ}
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {p : ℕ} [hp : Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
  {La₁ La : AddSubgroup (VC D N N')} {r : ℕ} {b₁ b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
  {c d : Fin r → Fin r → D.host.K} {n : ℕ} {ε : 𝓞 D.host.K} {Φ : LocallyConstant (Fin r → ℤ_[p]) ℂ} {Np : ℕ}

theorem P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_memOf__a6aea8f20882 (h : LB D cc δ p La b) (lam : Qbar →+* ℂ_[p]) {ξ : Fin r → D.host.K}
    (hξ : ∀ i, Ip D lam (ξ i)) (hN : PT p La (cv D cc δ b ξ)) : cv D cc δ b ξ ∈ La := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Xf».«XiMoveP».«LB».«memOf'» := P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_memOf__a6aea8f20882
