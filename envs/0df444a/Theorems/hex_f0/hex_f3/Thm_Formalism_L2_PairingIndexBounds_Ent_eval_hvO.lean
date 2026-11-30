-- Prove2me | Theorems.hex_f0.hex_f3.Thm_Formalism_L2_PairingIndexBounds_Ent_eval_hvO
-- name    : Formalism.L2.PairingIndexBounds.Ent.eval_hvO
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:06.412628+00:00
-- url     : https://prove2.me/theorems/f0f38236-12b1-58d0-b072-e30be19c9246
-- title:
--   Ent: eval hv O
-- statement:
--   The Ent construction uses the eval hv O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L654-L668
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L654-L668

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {R : Type} [CommRing R] {n : ℕ}

theorem Formalism.L2.PairingIndexBounds.Ent.eval_hvO (c : ℕ) (h : Fin c → ℕ) (hh : ∀ k, h k ≤ n) :
    (∏ k, ((Equiv.Perm.sign (revTail n (h k) (hh k)) : ℤ) : MvPolynomial (Fin n × Fin n) R)) *
      eval (fun v => algebraMap R (MvPolynomial (Fin n × Fin n) R) (ptO R n v)) (hvO (gX R n) (gY R n) c h) =
      ∏ k, lpF R n (n - h k) := by sorry
