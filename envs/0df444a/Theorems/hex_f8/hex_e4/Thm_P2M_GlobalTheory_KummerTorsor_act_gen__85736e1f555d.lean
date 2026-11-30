-- Prove2me | Theorems.hex_f8.hex_e4.Thm_P2M_GlobalTheory_KummerTorsor_act_gen__85736e1f555d
-- name    : P2M_GlobalTheory_KummerTorsor_act_gen__85736e1f555d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:15:22.451745+00:00
-- url     : https://prove2.me/theorems/f8e4e902-ba8e-554c-afe5-5bbaf99453df
-- title:
--   P2 M Global Theory Kummer Torsor act gen  85736e1f555d: P2 M Global Theory Kummer Torsor act gen  85736e1f555d
-- statement:
--   The P2 M Global Theory Kummer Torsor act gen  85736e1f555d construction uses the P2 M Global Theory Kummer Torsor act gen  85736e1f555d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L101-L103

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KummerTorsor
open GlobalTheory.KummerAlg
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {n : ℕ}
  (φ : MultilinearMap B (fun _ : Fin (n + 1) => L) B)

theorem P2M_GlobalTheory_KummerTorsor_act_gen__85736e1f555d (ζ : B) (hζ : ζ ^ (n + 1) = 1) (g : Multiplicative (ZMod (n + 1))) (f : L) :
    act φ ζ hζ g (gen φ f) = tw ζ g.toAdd • gen φ f := by sorry

alias «GlobalTheory».«KummerTorsor».«act_gen'» := P2M_GlobalTheory_KummerTorsor_act_gen__85736e1f555d
