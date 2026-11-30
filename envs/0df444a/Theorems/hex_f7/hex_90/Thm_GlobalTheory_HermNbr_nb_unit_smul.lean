-- Prove2me | Theorems.hex_f7.hex_90.Thm_GlobalTheory_HermNbr_nb_unit_smul
-- name    : GlobalTheory.HermNbr.nb_unit_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:15:05.966849+00:00
-- url     : https://prove2.me/theorems/f79008c9-504b-415a-b018-84f0de0e2b91
-- title:
--   Herm Nbr: nb unit smul
-- statement:
--   The Herm Nbr construction uses the nb unit smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitMulMemIff.lean#L144-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitMulMemIff.lean#L144-L154

import Mathlib
import Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerpEqPerpNb
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}

theorem GlobalTheory.HermNbr.nb_unit_smul (c : O ≃+* O) (cK : K ≃+* K)
    (hcK : ∀ x, cK (algebraMap O K x) = algebraMap O K (c x))
    {J : Matrix (Fin r) (Fin r) K} {L : Submodule O (Fin r → K)} {v : Fin r → K}
    {b : O} (hb : IsUnit b) : nb cK J L (b • v) = nb cK J L v := by sorry
