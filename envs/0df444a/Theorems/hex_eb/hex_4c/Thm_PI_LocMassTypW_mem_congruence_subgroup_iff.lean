-- Prove2me | Theorems.hex_eb.hex_4c.Thm_PI_LocMassTypW_mem_congruence_subgroup_iff
-- name    : PI.LocMassTypW.mem_congruence_subgroup_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:04:50.796544+00:00
-- url     : https://prove2.me/theorems/eb4c52c1-65f9-4454-afe1-0357b67ac10f
-- title:
--   Loc Mass Typ W: mem congruence subgroup iff
-- statement:
--   The Loc Mass Typ W construction uses the mem congruence subgroup iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/ColumnAdditionFixesTranspose.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/ColumnAdditionFixesTranspose.lean#L90-L93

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

theorem PI.LocMassTypW.mem_congruence_subgroup_iff {g : ℕ} {r : ℕ} {P : Frame E n r} {k : HA (Fv F v) σ J} :
    k ∈ K1 σ J v Λ g P ↔ k ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v ∧
      CongL (Λ := Λ) g (ratTup (F := F) (Fv F v) (F0 P)) (k • ratTup (F := F) (Fv F v) (F0 P)) := by sorry
