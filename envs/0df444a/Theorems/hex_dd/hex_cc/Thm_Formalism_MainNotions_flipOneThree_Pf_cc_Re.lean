-- Prove2me | Theorems.hex_dd.hex_cc.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_Re
-- name    : Formalism.MainNotions.flipOneThree.Pf.cc_Re
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:23:28.665258+00:00
-- url     : https://prove2.me/theorems/ddccb5b8-3ade-414e-88b4-60440bb77f91
-- title:
--   Pf: cc Re
-- statement:
--   The Pf construction uses the cc Re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L278-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L278-L284

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
variable {p n' : ℕ} (R : RS p n') {m : ℕ}
variable {X₁ X₂ X : Fin n' → Fin (m + 1) → ℤ}
variable {R}

theorem Formalism.MainNotions.flipOneThree.Pf.cc_Re {μ : Vsp R.Kf X₁ →ₗ[R.Kf] Vsp R.Kf X₂ →ₗ[R.Kf] Vsp R.Kf X} (hμ : IntB R μ)
    (hA : Ar 1 X = Ar 1 X₁ + Ar 1 X₂) (e : Edge R.W R.Qq (m + 1)) (he : IsEdge p n' 1 e) :
    ∀ F ∈ Re p R.ι R.σ R.w 1 X₁ e, ∀ z ∈ Re p R.ι R.σ R.w 1 X₂ e, μ F z ∈ Re p R.ι R.σ R.w 1 X e := by sorry
