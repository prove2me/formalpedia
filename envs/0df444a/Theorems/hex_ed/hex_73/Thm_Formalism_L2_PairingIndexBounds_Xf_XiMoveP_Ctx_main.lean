-- Prove2me | Theorems.hex_ed.hex_73.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ctx_main
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Ctx.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:44:30.325598+00:00
-- url     : https://prove2.me/theorems/ed7372ad-61c1-5004-bfb0-74e19a67b919
-- title:
--   Ctx: main
-- statement:
--   The Ctx construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L1324-L1388
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L1324-L1388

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

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Ctx.main (X : Ctx D cc δ p lam La₁ La b₁ b c d n ε Φ Np) {sg : ℤ} (hsg : sg = 1 ∨ sg = -1)
    (hS : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.SemiChar (tor0 D cc δ) La) {th : VC D N N' → ℂ}
    (hth : th ∈ ThSp D (tor0 D cc δ) La₁)
    (hW : ∀ x ∈ La, wPh D (tor0 D cc δ) p x = al D (tor0 D cc δ) x) (z : VC D N N') :
    Iop D (tor0 D cc δ) La₁ La th z =
      ((Real.sqrt ((La₁.addSubgroupOf La).index : ℝ) : ℝ) : ℂ) * (((p : ℂ) ^ (n * r))⁻¹ *
        ∑ a : Fin r → Fin (p ^ n), PhiR Φ a * ∑ y : Fin r → Fin (p ^ n),
          Ex ((sg : ℝ) * (Hf D (tor0 D cc δ) (cv D cc δ b₁ (lyc D p n ε y)) (cv D cc δ b₁ (vac D a))).im) *
            Wop D (tor0 D cc δ) p (cv D cc δ b₁ (lyc D p n ε y)) th z) := by sorry
