-- Prove2me | Theorems.hex_e8.hex_78.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_inv__61df5d0413f7
-- name    : P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_inv__61df5d0413f7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:55:51.783077+00:00
-- url     : https://prove2.me/theorems/e878cc2f-0414-4ce4-8c85-ee659d4e7a13
-- title:
--   P2 M PI DCRel Equiv Unitary Group Mass Formula gmap inv  61df5d0413f7: P2 M PI DCRel Equiv Unitary Group Mass Formula gmap inv  61df5d0413f7
-- statement:
--   The P2 M PI DCRel Equiv Unitary Group Mass Formula gmap inv  61df5d0413f7 construction uses the P2 M PI DCRel Equiv Unitary Group Mass Formula gmap inv  61df5d0413f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelativeEquivalence/DCRelEquivAllHolds.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelativeEquivalence/DCRelEquivAllHolds.lean#L73-L76

import Mathlib
import Definitions.hex_3a.hex_0e.Def_Formalism_PeriodIntegrals_DCRelEquiv
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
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
open PI PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}

theorem P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_inv__61df5d0413f7 {n : S.V ≃ₗ[E] S.V} {L : Submodule (𝓞 E) S.V} (hg : Formalism.HermitianLatticesTheory.gmap n L = L) :
    Formalism.HermitianLatticesTheory.gmap n⁻¹ L = L := by sorry

alias «PI».«DCRelEquiv».«UnitaryGroupMassFormula».«gmap_inv'» := P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_inv__61df5d0413f7
