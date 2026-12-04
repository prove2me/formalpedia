-- Prove2me | Theorems.hex_fd.hex_0a.Thm_Formalism_FourierDecayAlt_P_PBG_vand_ident
-- name    : Formalism.FourierDecayAlt.P.PBG.vand_ident
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:14:13.927321+00:00
-- url     : https://prove2.me/theorems/fd0a1a1c-91c4-57b0-92a1-fc84ad382285
-- title:
--   PBG: vand ident
-- statement:
--   The PBG construction uses the vand ident property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGSlice.lean#L108-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGSlice.lean#L108-L121

import Definitions.hex_f2.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGDegW
import Definitions.hex_11.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGInt
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Definitions.hex_80.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGSlice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants

theorem Formalism.FourierDecayAlt.P.PBG.vand_ident {n : ℕ} (τ : Fin n → ℂ) (hτ : Function.Injective τ) (t : ℂ) (m : Fin n) :
    ∑ i : Fin n, (∑ l : Fin n, t ^ (l : ℕ) * (Matrix.vandermonde τ)⁻¹ l i) * τ i ^ (m : ℕ) = t ^ (m : ℕ) := by sorry
