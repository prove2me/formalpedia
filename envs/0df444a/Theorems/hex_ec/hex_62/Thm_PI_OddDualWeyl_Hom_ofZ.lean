-- Prove2me | Theorems.hex_ec.hex_62.Thm_PI_OddDualWeyl_Hom_ofZ
-- name    : PI.OddDualWeyl.Hom.ofZ
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:49:40.434131+00:00
-- url     : https://prove2.me/theorems/ec62b9c2-a7c1-4e80-b8b2-43da133de53b
-- title:
--   Hom: of Z
-- statement:
--   The Hom construction uses the of Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OddDualWeylJacobian/HighestWeightMultiplicity.lean#L134-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OddDualWeylJacobian/HighestWeightMultiplicity.lean#L134-L139

import Mathlib
import Definitions.hex_e6.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_JacRev
import Definitions.hex_bf.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_HighestWeightMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
noncomputable section
open PI PI.OddDualWeyl
open PI.OddDualWeyl.Hom
variable {R : Type} [CommRing R] {k : ℕ}
variable {wt : Fin k × Fin k → ℤ} {δ : ℤ}

theorem PI.OddDualWeyl.Hom.ofZ {w : Fin k × Fin k → ℕ} {f : MvPolynomial (Fin k × Fin k) R} {m : ℤ}
    (h : IsWeightedHomogeneous (fun v => (w v : ℤ)) f m) : IsWeightedHomogeneous w f m.toNat := by sorry
