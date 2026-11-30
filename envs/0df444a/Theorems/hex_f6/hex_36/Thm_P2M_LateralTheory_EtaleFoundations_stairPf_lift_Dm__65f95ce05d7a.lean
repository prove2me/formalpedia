-- Prove2me | Theorems.hex_f6.hex_36.Thm_P2M_LateralTheory_EtaleFoundations_stairPf_lift_Dm__65f95ce05d7a
-- name    : P2M_LateralTheory_EtaleFoundations_stairPf_lift_Dm__65f95ce05d7a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:56:24.070539+00:00
-- url     : https://prove2.me/theorems/f636520c-cb8a-4306-90c3-8f9ddbda64ed
-- title:
--   P2 M Lateral Theory Etale Foundations stair Pf lift Dm  65f95ce05d7a: P2 M Lateral Theory Etale Foundations stair Pf lift Dm  65f95ce05d7a
-- statement:
--   The P2 M Lateral Theory Etale Foundations stair Pf lift Dm  65f95ce05d7a construction uses the P2 M Lateral Theory Etale Foundations stair Pf lift Dm  65f95ce05d7a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing.lean#L33-L35

import Definitions.hex_fd.hex_a2.Def_Development_EtaleCohomology_TateTwists_TensorVanishing_TensZero
import Definitions.hex_3a.hex_a4.Def_Development_EtaleCohomology_TateTwists_TensorVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.stairPf
variable {R : Type} [CommRing R] {C J T : Cx R}

theorem P2M_LateralTheory_EtaleFoundations_stairPf_lift_Dm__65f95ce05d7a (τ : Pair C J T) (U : Scheme.{0}) (w w' : ℤ) (hw : w + 1 = w') (x : Tens C J U w) :
    τ.lift U w' (Dm U w w' hw x) = Sec.map (T.d w w') (τ.lift U w x) := by sorry

alias «LateralTheory».«EtaleFoundations».«stairPf».«lift_Dm'» := P2M_LateralTheory_EtaleFoundations_stairPf_lift_Dm__65f95ce05d7a
