-- Prove2me | Theorems.hex_e0.hex_69.Thm_P2M_GroundTheory_Heights__Heights_DualStdGenDeg_range_eq_2e0f42311264
-- name    : P2M_GroundTheory_Heights__Heights_DualStdGenDeg_range_eq_2e0f42311264
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:58:12.515144+00:00
-- url     : https://prove2.me/theorems/e0695c04-a0db-58ba-bd01-ed501aad25cd
-- title:
--   P2 M Ground Theory Heights  Heights Dual Std Gen Deg range eq 2e0f42311264: P2 M Ground Theory Heights  Heights Dual Std Gen Deg range eq 2e0f42311264
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Std Gen Deg range eq 2e0f42311264 construction uses the P2 M Ground Theory Heights  Heights Dual Std Gen Deg range eq 2e0f42311264 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStdGenDeg.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStdGenDeg.lean#L24-L34

import Mathlib
import Definitions.hex_43.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ImportsFurther
import Definitions.hex_40.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStdGenDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.ChartRestriction.G.AI.I1 NumberField MvPolynomial
open GroundTheory.Heights₂.Heights.DualStdGenDeg

theorem P2M_GroundTheory_Heights__Heights_DualStdGenDeg_range_eq_2e0f42311264 {T Φ' : Type} [Field Φ'] {i : ℕ} (x' : (Σ k, Sum.elim (dualBlocks T) (PBlk i) k) → Φ') (d : Φ') :
    (Set.range fun p : (Σ k : FibreBlock (Sum.inr : Unit → Unit ⊕ Unit),
        fibreIdx (Sum.elim (dualBlocks T) (PBlk i)) Sum.inr k) => x' ⟨p.1.1, p.2⟩ / d) =
      Set.range fun t : T => x' (⟨Sum.inl (), t⟩ : Σ k, Sum.elim (dualBlocks T) (PBlk i) k) / d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualStdGenDeg».«range_eq» := P2M_GroundTheory_Heights__Heights_DualStdGenDeg_range_eq_2e0f42311264
