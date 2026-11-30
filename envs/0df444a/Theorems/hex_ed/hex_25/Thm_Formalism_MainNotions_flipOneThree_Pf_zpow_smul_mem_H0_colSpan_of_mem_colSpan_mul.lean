-- Prove2me | Theorems.hex_ed.hex_25.Thm_Formalism_MainNotions_flipOneThree_Pf_zpow_smul_mem_H0_colSpan_of_mem_colSpan_mul
-- name    : Formalism.MainNotions.flipOneThree.Pf.zpow_smul_mem_H0_colSpan_of_mem_colSpan_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:18:19.853346+00:00
-- url     : https://prove2.me/theorems/ed250d81-d242-5a9e-b991-441ad4f07d83
-- title:
--   Pf: zpow smul mem H0 col Span of mem col Span mul
-- statement:
--   The Pf construction uses the zpow smul mem H0 col Span of mem col Span mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/EdgeLatRS.lean#L57-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/EdgeLatRS.lean#L57-L71

import Definitions.hex_7b.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorBoundOfOrderBound
import Definitions.hex_46.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeLatRS
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.zpow_smul_mem_H0_colSpan_of_mem_colSpan_mul (O Kf : Type) [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf]
    (hinj : Function.Injective (algebraMap O Kf)) (m r : ℕ) (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam)
    (w : O) (hw : algebraMap O Kf w ≠ 0) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hg : IsUnit g.det)
    (F : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf)
    (hF : F ∈ H0 O m lam (colSpan O (g * lb_D (m + 1) r (algebraMap O Kf w)))) :
    (algebraMap O Kf w ^ (-(((Finset.univ.filter fun a : Fin (m + 1) => a.val < r).card : ℤ) *
      lam (Fin.last m)))) • F ∈ H0 O m lam (colSpan O g) := by sorry
