-- Prove2me | Theorems.hex_df.hex_4c.Thm_GlobalTheory_TypeSum_sm_onePlusCas
-- name    : GlobalTheory.TypeSum.sm_onePlusCas
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:37:30.151507+00:00
-- url     : https://prove2.me/theorems/df4c7560-b6d7-5419-a76e-a18ba467c345
-- title:
--   Type Sum: sm one Plus Cas
-- statement:
--   The Type Sum construction uses the sm one Plus Cas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IterateOnePlusCasOfEq.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IterateOnePlusCasOfEq.lean#L17-L21

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_a3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IterateOnePlusCasOfEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TypeSum
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}

theorem GlobalTheory.TypeSum.sm_onePlusCas (hσ : IsURepOn (UJset ε) σ) {d : ℕ} {X : Fin d → Mx n} (hX : ∀ i, X i ∈ lieSet ε)
    {v : H} (hv : Sm ε σ v) : Sm ε σ (onePlusCas σ X v) := by sorry
