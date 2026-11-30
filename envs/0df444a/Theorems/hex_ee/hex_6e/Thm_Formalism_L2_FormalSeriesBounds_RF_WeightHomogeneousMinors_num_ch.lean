-- Prove2me | Theorems.hex_ee.hex_6e.Thm_Formalism_L2_FormalSeriesBounds_RF_WeightHomogeneousMinors_num_ch
-- name    : Formalism.L2.FormalSeriesBounds.RF.WeightHomogeneousMinors.num_ch
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T00:50:21.347246+00:00
-- url     : https://prove2.me/theorems/ee6e5c3b-1ca7-47fa-82f8-fda444d9323f
-- title:
--   Weight Homogeneous Minors: num ch
-- statement:
--   The Weight Homogeneous Minors construction uses the num ch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/NormOneRowDegrees.lean#L178-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/NormOneRowDegrees.lean#L178-L191

import Definitions.hex_ac.hex_0e.Def_Formalism_LocalToGlobal_CharacterGerms_BlockMembershipNormOne
import Definitions.hex_1c.hex_63.Def_Formalism_LocalToGlobal_CharacterGerms_NormOneRowDegrees
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.RF
open Formalism.IncomingBounds Formalism.L2.Pj MvPolynomial
open Formalism.L2.FormalSeriesBounds.RF.WeightHomogeneousMinors
variable {C : Type} [Field C] {V : VF C} {d : ℕ} [NeZero d] {T : Type} {r : T → ℕ}
  {Orb : Type} {tau : Orb → Fin 2 → ZMod d → T} {o0 : Orb} {J0 : Fin 2 → Type} [∀ g, Fintype (J0 g)]
variable (X : RowData C V d (IIof r tau o0) J0) (F : Flag X)
  (hty : ∀ g (x : IIof r tau o0 g), (X.G g).ty (Sum.inl x) = x.1)
  (std : ∀ g t (c : Fin (X.rkF g t)), ((F.en g t c).2 : ℕ) = c.val)
include hty

theorem Formalism.L2.FormalSeriesBounds.RF.WeightHomogeneousMinors.num_ch (g0 : Fin 2) (t0 : ZMod d) (c0 : ℕ) (g : Fin 2) (t : ZMod d) (u : ℕ) :
    u • (if X.n ≤ X.n ∧ X.n ≤ X.rkF g t ∧ (g = g0 ∧ t = t0) ∧ c0 < X.n then 1 else 0) =
      ∑ k ∈ Finset.Icc (c0 + 1) (r (tau o0 g0 t0)), (if g0 = g ∧ t0 = t ∧ k = X.n then u else 0) := by sorry
