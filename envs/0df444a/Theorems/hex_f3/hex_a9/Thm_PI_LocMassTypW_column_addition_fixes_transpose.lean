-- Prove2me | Theorems.hex_f3.hex_a9.Thm_PI_LocMassTypW_column_addition_fixes_transpose
-- name    : PI.LocMassTypW.column_addition_fixes_transpose
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:45:15.768556+00:00
-- url     : https://prove2.me/theorems/f3a9aa81-29a9-586b-a020-d3ea7dad348c
-- title:
--   Loc Mass Typ W: column addition fixes transpose
-- statement:
--   The Loc Mass Typ W construction uses the column addition fixes transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/ColumnAdditionFixesTranspose.lean#L102-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/ColumnAdditionFixesTranspose.lean#L102-L108

import Definitions.hex_a6.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_StepW
import Definitions.hex_fa.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_ColumnAdditionFixesTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))
variable {σ J v Λ}

theorem PI.LocMassTypW.column_addition_fixes_transpose {g : ℕ} {r : ℕ} {P : Frame E n r} {a : HA (Fv F v) σ J}
    (ha : a ∈ K1 σ J v Λ g P) : a⁻¹ ∈ K1 σ J v Λ g P := by sorry
