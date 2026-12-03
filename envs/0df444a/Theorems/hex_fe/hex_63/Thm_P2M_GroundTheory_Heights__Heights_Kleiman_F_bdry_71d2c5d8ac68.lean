-- Prove2me | Theorems.hex_fe.hex_63.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_F_bdry_71d2c5d8ac68
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_F_bdry_71d2c5d8ac68
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:43:34.694739+00:00
-- url     : https://prove2.me/theorems/fe633e59-a47b-4c53-be3c-e8ac4d87c752
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman F bdry 71d2c5d8ac68: P2 M Ground Theory Heights  Heights Kleiman F bdry 71d2c5d8ac68
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman F bdry 71d2c5d8ac68 construction uses the P2 M Ground Theory Heights  Heights Kleiman F bdry 71d2c5d8ac68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L238-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L238-L255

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_F_bdry_71d2c5d8ac68 (i : ℕ) (z : Cech.Cochain (fun K : Chart x => ↥(((G.twist (B.pow n)).twist (twistSys S x c)).sub K)) i)
    (hz : z ∈ Cech.bdry (fun K : Chart x => ↥(((G.twist (B.pow n)).twist (twistSys S x c)).sub K))
      ((G.twist (B.pow n)).twist (twistSys S x c)).res i) :
    Fmap η M₀ n c hG hB i z ∈ Cech.bdryDeg (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀))
      (degLoc (twGraded η M₀) c) locResS i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«F_bdry» := P2M_GroundTheory_Heights__Heights_Kleiman_F_bdry_71d2c5d8ac68
