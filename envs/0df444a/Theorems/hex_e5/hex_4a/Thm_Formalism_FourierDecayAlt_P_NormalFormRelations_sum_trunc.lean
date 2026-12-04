-- Prove2me | Theorems.hex_e5.hex_4a.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_sum_trunc
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.sum_trunc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:57:35.233212+00:00
-- url     : https://prove2.me/theorems/e54a0de8-6524-5ef0-a58b-455ff137adbf
-- title:
--   Normal Form Relations: sum trunc
-- statement:
--   The Normal Form Relations construction uses the sum trunc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NfTieHatSOf.lean#L48-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NfTieHatSOf.lean#L48-L61

import Definitions.hex_69.hex_34.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_EvQTrJBFF
import Definitions.hex_13.hex_37.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFFinal
import Definitions.hex_ae.hex_36.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_Vander
import Definitions.hex_a5.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreNS
import Definitions.hex_a0.hex_45.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NfTieHatSOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.MainStatements.NFTie
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
noncomputable section

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.sum_trunc {E : Type} [AddCommGroup E] [Module ℂ E] {Q o : ℕ} (x : ℂ) (v : Fin (Q + 1) → E)
    (hv : ∀ q : Fin (Q + 1), o < q → v q = 0) :
    ∑ q : Fin (Q + 1), x ^ (q : ℕ) • v q =
      ∑ j : Fin (o + 1), x ^ (j : ℕ) • (if h : (j : ℕ) < Q + 1 then v ⟨j, h⟩ else 0) := by sorry
