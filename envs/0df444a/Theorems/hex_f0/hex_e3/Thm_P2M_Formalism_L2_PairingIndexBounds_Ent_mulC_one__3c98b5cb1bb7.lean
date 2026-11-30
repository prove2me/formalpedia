-- Prove2me | Theorems.hex_f0.hex_e3.Thm_P2M_Formalism_L2_PairingIndexBounds_Ent_mulC_one__3c98b5cb1bb7
-- name    : P2M_Formalism_L2_PairingIndexBounds_Ent_mulC_one__3c98b5cb1bb7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:22:53.409274+00:00
-- url     : https://prove2.me/theorems/f0e3bf11-c60f-5b57-8ed6-7e5f7934a860
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Ent mul C one  3c98b5cb1bb7: P2 M Formalism L2 Pairing Index Bounds Ent mul C one  3c98b5cb1bb7
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Ent mul C one  3c98b5cb1bb7 construction uses the P2 M Formalism L2 Pairing Index Bounds Ent mul C one  3c98b5cb1bb7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L592-L594
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L592-L594

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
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
variable {S : Type*} [CommRing S] {n : ℕ}

theorem P2M_Formalism_L2_PairingIndexBounds_Ent_mulC_one__3c98b5cb1bb7 (x : Fin n → ℕ → S) : mulC (1 : Matrix (Fin n) (Fin n) S) x = x := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Ent».«mulC_one'» := P2M_Formalism_L2_PairingIndexBounds_Ent_mulC_one__3c98b5cb1bb7
