-- Prove2me | Theorems.hex_ee.hex_bf.Thm_Formalism_MainNotions_LemmaBAlt_lifted_column_order
-- name    : Formalism.MainNotions.LemmaBAlt.lifted_column_order
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:26:23.953902+00:00
-- url     : https://prove2.me/theorems/eebf64e7-0755-5eb1-8494-7b7a349ae8e2
-- title:
--   Lemma BAlt: lifted column order
-- statement:
--   The Lemma BAlt construction uses the lifted column order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnOrder.lean#L145-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnOrder.lean#L145-L191

import Definitions.hex_14.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_SelfDualLatticesOneOrbit
import Definitions.hex_e2.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p f : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p f) O] {N r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.lifted_column_order (hF : FrobCong p f) (S : UniformizedDVR p O) (hsq : S.SqP) (LL : LiftLetters (Fin N))
    (g g' : Matrix (Fin (r + K)) (Fin (r + K)) (WF p f)) (hg : IsGLW g) (hg' : IsGLW g') (z : ℤ)
    (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (H : ColOK LL mu c) (hmono : Monotone LL.pos)
    (hz : ∀ i, LL.pos i ≤ z)
    (hposc : ∀ i j : Fin N, i < j → IsUsed mu c i → IsCostly mu c j → LL.pos i < LL.pos j)
    (J : Finset (Fin (r + K))) :
    InWjRg p f O S.w r LL g' (KKc p f (O := O) LL g z mu c J) (oc (fun i => p ^ (z - LL.pos i).toNat) mu c) := by sorry
