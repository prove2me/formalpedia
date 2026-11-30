-- Prove2me | Theorems.hex_e6.hex_ee.Thm_UpperTheory_Cb_BimoduleProjections_same_of
-- name    : UpperTheory.Cb.BimoduleProjections.same_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:49:55.669134+00:00
-- url     : https://prove2.me/theorems/e6ee13e7-2acd-542a-ba33-022f12a993ff
-- title:
--   Bimodule Projections: same of
-- statement:
--   The Bimodule Projections construction uses the same of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L94-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L94-L106

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory UpperTheory.Cb UpperTheory.Cb.BimoduleProjections

theorem UpperTheory.Cb.BimoduleProjections.same_of {q : ℕ} {i : ℤ} {B Y0 Y1 S S' : Scheme.{0}} (p : Y0 ⟶ B) (g : Y1 ⟶ Y0) (t : S ⟶ B) (a : S' ⟶ S)
    (h0 : Eqv _ (sch.map (pullback.fst (pullback.snd p t) a)) (tw q i))
    (h1 : Eqv _ (sch.map (pullback.fst (pullback.snd (g ≫ p) t) a)) (tw q i))
    (h2 : Eqv _ (sch.map (pullback.fst (𝟙 S) a)) (tw q i)) : Same q i p g t (a ≫ t) := by sorry
