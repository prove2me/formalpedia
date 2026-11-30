-- Prove2me | Theorems.hex_fa.hex_46.Thm_P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_unitM__2cbd161a208a
-- name    : P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_unitM__2cbd161a208a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:56:28.427531+00:00
-- url     : https://prove2.me/theorems/fa46be65-d479-570b-8c1e-fcb53f59010b
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map unit M  2cbd161a208a: P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map unit M  2cbd161a208a
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map unit M  2cbd161a208a construction uses the P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map unit M  2cbd161a208a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L436-L439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L436-L439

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

theorem P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_unitM__2cbd161a208a {n m : ℕ} (I : Fin m → Fin n) : (unitM A I).map f = unitM B I := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Ent».«BidetPairing».«map_unitM'» := P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_unitM__2cbd161a208a
