-- Prove2me | Theorems.hex_e3.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_F_d_6810f8cf7ced
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_F_d_6810f8cf7ced
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:50:00.871933+00:00
-- url     : https://prove2.me/theorems/e354c5a5-d93e-44ec-8007-d94bfa62399e
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman F d 6810f8cf7ced: P2 M Ground Theory Heights  Heights Kleiman F d 6810f8cf7ced
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman F d 6810f8cf7ced construction uses the P2 M Ground Theory Heights  Heights Kleiman F d 6810f8cf7ced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L166-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L166-L188

import Mathlib
import Definitions.hex_4b.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitLoc
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Pointwise AddMonoidAlgebra
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {r : ℕ}
variable (η : Fin (r + 1) → Ω) (M₀ : FinGradedSub (S := S) (x := x) Ω) (n : ℕ) (c : ℤ)
variable {G B : SubSystem S x Ω} (hG : ∀ I, M₀.tilde 0 I = G.sub I)
  (hB : ∀ I, Submodule.span (chartRing S x I) (Set.range η) = B.sub I)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_F_d_6810f8cf7ced (i : ℕ) (t : Cech.Cochain (fun K : Chart x => ↥(((G.twist (B.pow n)).twist (twistSys S x c)).sub K)) i) :
    Fmap η M₀ n c hG hB (i + 1) (Cech.d _ ((G.twist (B.pow n)).twist (twistSys S x c)).res i t) =
      Cech.d (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) locResS i (Fmap η M₀ n c hG hB i t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«F_d» := P2M_GroundTheory_Heights__Heights_Kleiman_F_d_6810f8cf7ced
