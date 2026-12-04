-- Prove2me | Theorems.hex_e4.hex_a8.Thm_GlobalTheory_TypeSum_DerFamCont_tendsto_prod
-- name    : GlobalTheory.TypeSum.DerFamCont.tendsto_prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:52:42.740109+00:00
-- url     : https://prove2.me/theorems/e4a88918-3d52-519c-9064-1e181bf86541
-- title:
--   Der Fam Cont: tendsto prod
-- statement:
--   The Der Fam Cont construction uses the tendsto prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContinuousOnRightDerivativeFamilyModerateGrowth.lean#L137-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContinuousOnRightDerivativeFamilyModerateGrowth.lean#L137-L164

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

theorem GlobalTheory.TypeSum.DerFamCont.tendsto_prod {f : Mx n → ℂ} {α : Type} {L : Filter α} {g₀ : Mx n} {c : ℂ} {N : ℕ}
    (hf : ∀ X ∈ lieSet ε, ∃ (f' : Mx n → ℂ) (C : ℝ),
      (∀ g ∈ UJset ε, HasDerivAt (fun t : ℝ => f (g * NormedSpace.exp (t • X))) (f' g) 0) ∧
      ∀ g ∈ UJset ε, ‖f' g‖ ≤ C * (1 + hs g) ^ N) :
    ∀ (d : ℕ) (Y : Fin d → Mx n) (t : α → Fin d → ℝ) (a : α → Mx n), (∀ i, Y i ∈ lieSet ε) →
      (∀ i, Tendsto (fun p => t p i) L (𝓝 0)) → (∀ p, a p ∈ UJset ε) → Tendsto a L (𝓝 g₀) →
      Tendsto (fun p => f (a p)) L (𝓝 c) →
      Tendsto (fun p => f (a p * (List.ofFn fun i => NormedSpace.exp (t p i • Y i)).prod)) L (𝓝 c) := by sorry
