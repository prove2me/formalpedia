-- Prove2me | Theorems.hex_e1.hex_a2.Thm_UpperTheory_Cb_BimoduleProjections_sub_iff
-- name    : UpperTheory.Cb.BimoduleProjections.sub_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:49:59.676582+00:00
-- url     : https://prove2.me/theorems/e1a2b040-63c9-5519-b03b-58de15cbd28b
-- title:
--   Bimodule Projections: sub iff
-- statement:
--   The Bimodule Projections construction uses the sub iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L54-L56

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

theorem UpperTheory.Cb.BimoduleProjections.sub_iff (q : ℕ) (i m : ℤ) {P P' : Scheme.{0}} (f : P' ⟶ P) (b : Function.Bijective (pl q i f m)) :
    Subsingleton (Ht q (sch.obj P) m i) ↔ Subsingleton (Ht q (sch.obj P') m i) := by sorry
