-- Prove2me | Theorems.hex_fc.hex_26.Thm_WeilConjectures_Homological_conjugateEquiv_sheafPushforwardContinuousNatTrans
-- name    : WeilConjectures.Homological.conjugateEquiv_sheafPushforwardContinuousNatTrans
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:31.254267+00:00
-- url     : https://prove2.me/theorems/fc26526c-9e4d-5870-9be7-824284c8c29d
-- title:
--   Conjugates of sheaf pushforwards along adjunctions of sites
-- statement:
--   For adjunctions $F\dashv G$, $F'\dashv G'$ of continuous functors of sites and $\tau:F\to F'$, the conjugate of the sheaf pushforward of $\tau$ (for the induced adjunctions of sheaf categories) is the sheaf pushforward of the conjugate of $\tau$.
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.8 (tag 0B65), p. 38 (transformations of left adjoints and of right adjoints correspond). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
variable {C D : Type*} [Category* C] [Category* D] (J : GrothendieckTopology C)
  (K : GrothendieckTopology D) (A : Type*) [Category* A]
  {F F' : C ⥤ D} {G G' : D ⥤ C} (adj : F ⊣ G) (adj' : F' ⊣ G')
  [F.IsContinuous J K] [F'.IsContinuous J K] [G.IsContinuous K J] [G'.IsContinuous K J]

theorem WeilConjectures.Homological.conjugateEquiv_sheafPushforwardContinuousNatTrans (τ : F ⟶ F') :
    conjugateEquiv (adj.sheafPushforwardContinuous (E := A) J K)
        (adj'.sheafPushforwardContinuous (E := A) J K)
        (Functor.sheafPushforwardContinuousNatTrans τ A J K) =
      Functor.sheafPushforwardContinuousNatTrans (conjugateEquiv adj' adj τ) A K J := by sorry
