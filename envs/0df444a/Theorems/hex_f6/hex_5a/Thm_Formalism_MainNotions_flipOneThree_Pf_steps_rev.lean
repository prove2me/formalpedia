-- Prove2me | Theorems.hex_f6.hex_5a.Thm_Formalism_MainNotions_flipOneThree_Pf_steps_rev
-- name    : Formalism.MainNotions.flipOneThree.Pf.steps_rev
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:04:08.641054+00:00
-- url     : https://prove2.me/theorems/f65ac9b1-d29f-55aa-8309-62ef698c7621
-- title:
--   Pf: steps rev
-- statement:
--   The Pf construction uses the steps rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ResidueClassCountOfTensorBasisInclusion.lean#L49-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ResidueClassCountOfTensorBasisInclusion.lean#L49-L86

import Definitions.hex_46.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeLatRS
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
variable {p n' : ℕ} (R : RS p n') {m : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.steps_rev (lamO : Fin n' → Fin (m + 1) → ℤ) (hdom : IsDominant lamO) (e : Edge R.W R.Qq (m + 1))
    (he : IsEdge p n' 1 e) :
    (∀ P ∈ Hten R.O lamO (fun s => LeAt p R.ι R.σ R.w s.val e),
      (algebraMap R.O R.Kf R.w ^ (-Elast lamO)) • P ∈ Hten R.O lamO (fun s => extO R.O R.ι R.σ s.val e.src)) ∧
    (∀ P ∈ Hten R.O lamO (fun s => extO R.O R.ι R.σ s.val e.tgt),
      (algebraMap R.O R.Kf R.w ^ (-Elast lamO)) • P ∈ Hten R.O lamO (fun s => LeAt p R.ι R.σ R.w s.val e)) := by sorry
