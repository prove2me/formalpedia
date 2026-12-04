-- Prove2me | Theorems.hex_fa.hex_8f.Thm_Formalism_L2_GlobalTheoryTheory_LemB_ten_eq_psi
-- name    : Formalism.L2.GlobalTheoryTheory.LemB.ten_eq_psi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:27:32.188337+00:00
-- url     : https://prove2.me/theorems/fa8ff7fa-3616-5cea-924c-03d7d1003e20
-- title:
--   Lem B: ten eq psi
-- statement:
--   The Lem B construction uses the ten eq psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/PairingEqLimitPairing.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/PairingEqLimitPairing.lean#L32-L43

import Definitions.hex_c3.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_IntegralTensorBasisLinIndep
import Definitions.hex_b7.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_PairingContinuityBound
import Definitions.hex_c0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_PairingEqLimitPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (τ₀ : ι) (κ : ι → Type) [∀ τ, Fintype (κ τ)]
  [∀ τ, DecidableEq (κ τ)] (b : ∀ τ, κ τ → MvPolynomial (Fin N × Fin N) ℂ) (O : Subring ℂ)

theorem Formalism.L2.GlobalTheoryTheory.LemB.ten_eq_psi (g : ∀ τ, κ τ) :
    Formalism.L2.Forms.ten (fun τ => b τ (g τ)) = mvPolynomialProductExtension τ₀ κ b (Pi.single (gRest τ₀ κ g) (b τ₀ (g τ₀))) := by sorry
