-- Prove2me | Theorems.hex_ec.hex_6a.Thm_PI_LocMassTypW_dot_mulVec_mulVec
-- name    : PI.LocMassTypW.dot_mulVec_mulVec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:23:19.443926+00:00
-- url     : https://prove2.me/theorems/ec6a827f-88c2-580a-a851-2a016a195ae0
-- title:
--   Loc Mass Typ W: dot mul Vec mul Vec
-- statement:
--   The Loc Mass Typ W construction uses the dot mul Vec mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WProof.lean#L130-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WProof.lean#L130-L132

import Definitions.hex_51.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitDecomp
import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v)

theorem PI.LocMassTypW.dot_mulVec_mulVec {K : Type} [CommRing K] {n : ℕ} (M N : Matrix (Fin n) (Fin n) K)
    (u w : Fin n → K) : (M *ᵥ u) ⬝ᵥ (N *ᵥ w) = u ⬝ᵥ ((Mᵀ * N) *ᵥ w) := by sorry
