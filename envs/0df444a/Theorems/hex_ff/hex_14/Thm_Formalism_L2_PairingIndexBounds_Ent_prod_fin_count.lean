-- Prove2me | Theorems.hex_ff.hex_14.Thm_Formalism_L2_PairingIndexBounds_Ent_prod_fin_count
-- name    : Formalism.L2.PairingIndexBounds.Ent.prod_fin_count
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:28:44.388136+00:00
-- url     : https://prove2.me/theorems/ff14a58e-a502-4d29-b3d6-c88dd5458c89
-- title:
--   Ent: prod fin count
-- statement:
--   The Ent construction uses the prod fin count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L338-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L338-L350

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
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

theorem Formalism.L2.PairingIndexBounds.Ent.prod_fin_count {M : Type*} [CommMonoid M] {c n : ℕ} (g : Fin c → ℕ) (hg : ∀ k, g k ≤ n) (F : ℕ → M)
    (hF : F 0 = 1) :
    ∏ k : Fin c, F (g k) =
      ∏ s : Fin n, F (s.val + 1) ^ (Finset.univ.filter fun k : Fin c => g k = s.val + 1).card := by sorry
