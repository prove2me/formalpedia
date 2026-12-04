-- Prove2me | Theorems.hex_fa.hex_6c.Thm_GlobalTheory_HolRead_Holo_differentiableOn_of_killed
-- name    : GlobalTheory.HolRead.Holo.differentiableOn_of_killed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:52:01.715507+00:00
-- url     : https://prove2.me/theorems/fa6c38ed-2947-582e-85ff-3e89379c5a2e
-- title:
--   Holo: differentiable On of killed
-- statement:
--   The Holo construction uses the differentiable On of killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnFramesOfKilledNilpotentDerivativ.lean#L306-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnFramesOfKilledNilpotentDerivativ.lean#L306-L336

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_69.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramSchmidtFlagDomainOrthonormalFramesStatement
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFramesOfKilledNilpotentDerivativ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.HolRead Filter
open scoped Topology Classical
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.Holo
variable {E : Type} [Field E] {Ψ : Finset (E →+* ℂ)} {r : ℕ}

theorem GlobalTheory.HolRead.Holo.differentiableOn_of_killed (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r)
    (la : Wt X.Ψ r) (Q : Frame X.Ψ r → ℂ)
    (hQ : ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, Q (rmul x b) = bchar la b * Q x)
    (hk : ∀ y, IsUnitFr X y → ∃ ℓ : Frame X.Ψ r →L[ℝ] ℂ,
      HasFDerivWithinAt (fun Z : Frame X.Ψ r => Q (rmul y (expFr Z))) ℓ (unitLie X) 0 ∧
      ∀ (τ : X.Ψ) (c d : Fin r), c < d → ∀ Z ∈ unitLie X, ∀ Z' ∈ unitLie X,
        Z + Complex.I • Z' = unitFr τ c d → ℓ Z + Complex.I * ℓ Z' = 0) :
    DifferentiableOn ℂ Q X.dom := by sorry
