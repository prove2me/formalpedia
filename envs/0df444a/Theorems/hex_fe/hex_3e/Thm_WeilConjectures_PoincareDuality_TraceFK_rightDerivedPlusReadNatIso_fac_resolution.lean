-- Prove2me | Theorems.hex_fe.hex_3e.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedPlusReadNatIso_fac_resolution
-- name    : WeilConjectures.PoincareDuality.TraceFK.rightDerivedPlusReadNatIso_fac_resolution
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:34:14.176362+00:00
-- url     : https://prove2.me/theorems/fe3e16f2-8f8c-5bb7-be9f-9763058a51aa
-- title:
--   Reading derived functors on a chosen resolution
-- statement:
--   The identification $H^n(RF(G[0]))\cong R^nF(G)$ is computed on any injective resolution.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e1.hex_02.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPlusRightDerivedNat

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian

theorem WeilConjectures.PoincareDuality.TraceFK.rightDerivedPlusReadNatIso_fac_resolution
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] {X : A} (R : InjectiveResolution X) (n : ℕ) :
    (rightDerivedPlusReadNatIso F n).hom.app X =
      (derivedPushReadbackIso F R n).hom ≫ (R.isoRightDerivedObj F n).inv := by sorry
