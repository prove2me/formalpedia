-- Prove2me | Theorems.hex_e0.hex_d7.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_h_expand
-- name    : PI.UnitaryGroupMassFormula.CntFormula.FC.h_expand
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:53:14.650443+00:00
-- url     : https://prove2.me/theorems/e0d781bb-d94b-58df-ad8f-d7bb086630b5
-- title:
--   FC: h expand
-- statement:
--   The FC construction uses the h expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensGFC.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensGFC.lean#L32-L39

import Mathlib
import Definitions.hex_e6.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGF
import Definitions.hex_37.hex_be.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensInert
import Definitions.hex_c6.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S ValuativeRel
open Classical
open PI.UnitaryGroupMassFormula.CntFormula.FC
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]

theorem PI.UnitaryGroupMassFormula.CntFormula.FC.h_expand (H : Loc.HermSp M V) {n : ℕ} (b : Fin n → V) (c d : Fin n → E) :
    H.h (∑ k, c k • b k) (∑ l, d l • b l) = ∑ k, ∑ l, c k * M.L.cj (d l) * H.h (b k) (b l) := by sorry
