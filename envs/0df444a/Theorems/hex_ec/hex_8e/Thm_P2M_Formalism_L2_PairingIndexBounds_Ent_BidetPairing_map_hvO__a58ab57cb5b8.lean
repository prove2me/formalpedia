-- Prove2me | Theorems.hex_ec.hex_8e.Thm_P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_hvO__a58ab57cb5b8
-- name    : P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_hvO__a58ab57cb5b8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:22:36.019845+00:00
-- url     : https://prove2.me/theorems/ec8e563c-4dc8-54cc-961b-a3bd186d6b3f
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map hv O  a58ab57cb5b8: P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map hv O  a58ab57cb5b8
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map hv O  a58ab57cb5b8 construction uses the P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map hv O  a58ab57cb5b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L425-L434
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L425-L434

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing
variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

theorem P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_hvO__a58ab57cb5b8 {n : ℕ} (x : Fin n → ℕ → A) (c : ℕ) (h : Fin c → ℕ) :
    map f (hvO (fun a i => C (x a i)) (yV A n) c h) = hvO (fun a i => C (f (x a i))) (yV B n) c h := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Ent».«BidetPairing».«map_hvO'» := P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_hvO__a58ab57cb5b8
