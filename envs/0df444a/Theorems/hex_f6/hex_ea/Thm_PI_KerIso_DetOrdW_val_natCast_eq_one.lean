-- Prove2me | Theorems.hex_f6.hex_ea.Thm_PI_KerIso_DetOrdW_val_natCast_eq_one
-- name    : PI.KerIso.DetOrdW.val_natCast_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T05:33:16.496811+00:00
-- url     : https://prove2.me/theorems/f6ea5023-1571-47da-92c7-8aee6a380ca8
-- title:
--   Det Ord W: val nat Cast eq one
-- statement:
--   The Det Ord W construction uses the val nat Cast eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DeterminantKernelOrder/ValNatCastEqOne.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DeterminantKernelOrder/ValNatCastEqOne.lean#L14-L27

import Mathlib
import Definitions.hex_c3.hex_c2.Def_Formalism_PeriodIntegrals_KerIso
import Definitions.hex_e5.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DeterminantKernelOrder_ValNatCastEqOne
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
open NumberField
open PI PI.KerIso PI.KerIso.DetOrdW
open IsDedekindDomain
variable {K : Type} [Field K] [NumberField K]

theorem PI.KerIso.DetOrdW.val_natCast_eq_one (𝔭 : HeightOneSpectrum (𝓞 K)) {p s : ℕ}
    (hp : ((p : ℕ) : 𝓞 K) ∈ 𝔭.asIdeal) (hs : Nat.Coprime s p) :
    𝔭.valuation K (s : K) = 1 := by sorry
