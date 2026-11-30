-- Prove2me | Theorems.hex_dd.hex_09.Thm_PI_NRL_pre_rowvec
-- name    : PI.NRL.pre_rowvec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:31:05.210786+00:00
-- url     : https://prove2.me/theorems/dd094fee-4d52-5a6e-aeb7-c7057cf9b01d
-- title:
--   NRL: pre rowvec
-- statement:
--   The NRL construction uses the pre rowvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/PreRowvec.lean#L15-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/PreRowvec.lean#L15-L63

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_a0.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_GlobalDual
import Definitions.hex_e5.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_PreRowvec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRL
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.NRL.pre_rowvec (Λ : Submodule (𝓞 E) S.V) (hint : IntLat Λ) (Tn : ℕ) (F : LFlag S r ((Tn : ℕ) : E))
    (hz : F.fl.z ∈ Λ) (g : 𝓞 E)
    (hdual : ∀ c : Fin r, ∃ y ∈ Λ, (∀ i, i ≠ c → S.hT y (F.fl.e i) = 0) ∧
      ∃ q : 𝓞 E, S.hT y (F.fl.e c) = ((1 + g * q : 𝓞 E) : E))
    (hTg : ∃ x y : 𝓞 E, x * (Tn : 𝓞 E) + y * g = 1) (a : Fin r) (t : Fin (r + 1) → 𝓞 E) :
    ∃ v ∈ Λ, (∀ i, i ≤ a → S.hT v (F.fl.e i) = 0) ∧
      ∀ c, Fin.castSucc a < c → ∃ q : 𝓞 E, S.hT v (frame F c) = ((t c + g * q : 𝓞 E) : E) := by sorry
