-- Prove2me | Theorems.hex_f2.hex_00.Thm_Formalism_MainNotions_G_Joints_le_valuation_iff_twist_order
-- name    : Formalism.MainNotions.G.Joints.le_valuation_iff_twist_order
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:18:06.246053+00:00
-- url     : https://prove2.me/theorems/f2001d26-ca8b-4124-b71e-a30094192ab9
-- title:
--   Joints: le valuation iff twist order
-- statement:
--   The Joints construction uses the le valuation iff twist order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L944-L956
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L944-L956

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.le_valuation_iff_twist_order {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} [NeZero n] (LL : Letters ι) (S : Set ι)
    (G : MvPolynomial (ι × Fin n) R) (k : ℤ) :
    ((k : ℤ) : WithTop ℤ) ≤ valS LL S G ↔ PGe k (twistSub LL S (lastIdx n) G) := by sorry
