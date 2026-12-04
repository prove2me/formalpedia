-- Prove2me | Theorems.hex_fe.hex_eb.Thm_GlobalTheory_TypeSum_DerFamCont_exists_chart_UJ
-- name    : GlobalTheory.TypeSum.DerFamCont.exists_chart_UJ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:52:20.421391+00:00
-- url     : https://prove2.me/theorems/feeb42dd-0e99-5c39-b414-fd96027f556d
-- title:
--   Der Fam Cont: exists chart UJ
-- statement:
--   The Der Fam Cont construction uses the exists chart UJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContinuousOnRightDerivativeFamilyModerateGrowth.lean#L84-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContinuousOnRightDerivativeFamilyModerateGrowth.lean#L84-L110

import Mathlib
import Definitions.hex_cc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotMemOfMulExp
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupSecondKindCoordinatesNearOne
import Definitions.hex_8b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOnRightDerivativeFamilyModerateGrowth
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped Topology
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.DerFamCont
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.TypeSum.DerFamCont.exists_chart_UJ (ε : Fin n → Bool) :
    ∃ (N : ℕ) (Y : Fin N → Mx n) (Ψ : Mx n → Fin N → ℝ), (∀ i, Y i ∈ lieSet ε) ∧ Tendsto Ψ (𝓝 1) (𝓝 0) ∧
      ∀ᶠ a in 𝓝 (1 : Mx n), a ∈ UJset ε → (List.ofFn fun i => NormedSpace.exp (Ψ a i • Y i)).prod = a := by sorry
