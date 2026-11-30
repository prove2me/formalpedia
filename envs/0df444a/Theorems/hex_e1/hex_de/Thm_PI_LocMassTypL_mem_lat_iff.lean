-- Prove2me | Theorems.hex_e1.hex_de.Thm_PI_LocMassTypL_mem_lat_iff
-- name    : PI.LocMassTypL.mem_lat_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:44:56.008369+00:00
-- url     : https://prove2.me/theorems/e1de7d79-cde0-5754-815c-2722a8050b7e
-- title:
--   Loc Mass Typ L: mem lat iff
-- statement:
--   The Loc Mass Typ L construction uses the mem lat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/MemSecondProjectionIff.lean#L128-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/MemSecondProjectionIff.lean#L128-L144

import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
import Definitions.hex_36.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_LatBasis
import Definitions.hex_e9.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_MemSecondProjectionIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypL
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
  PI.LocMassTypW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v) {n : ℕ}

theorem PI.LocMassTypL.mem_lat_iff {J : Matrix (Fin n) (Fin n) E} {Λ : Set (Fin n → E)} (hSD : IsSDLoc σ J v Λ)
    (y : Fin n → Fv F v ⊗[F] E) :
    y ∈ latLoc (E := E) v Λ ↔ c1 D y ∈ (latLoc (E := E) v Λ).map (pr1 D) ∧
      c2 D y ∈ (latLoc (E := E) v Λ).map (pr2 D) := by sorry
