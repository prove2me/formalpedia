-- Prove2me | Theorems.hex_ee.hex_1b.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_key_ineq
-- name    : Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.key_ineq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:37:41.788589+00:00
-- url     : https://prove2.me/theorems/ee1b80f5-1425-5b10-ae3c-3d0c573a8a55
-- title:
--   Scaled Lattice Norms: key ineq
-- statement:
--   The Scaled Lattice Norms construction uses the key ineq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L349-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L349-L391

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms

theorem Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.key_ineq {S : Type} [Fintype S] (N r d : S → ℝ) (nb δ H : ℝ) (hnb : 0 < nb) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 3) (hN : ∀ s, |N s - nb| ≤ δ * nb) (hr : ∀ s, 0 ≤ r s) (hd : ∀ s, d s ≤ r s * H)
    (hR : 0 < ∑ s, r s) :
    -(∑ s, N s * d s) / (∑ s, N s * r s) ≤
      -(∑ s, d s) / (∑ s, r s) + 3 * δ * (-(∑ s, d s) / (∑ s, r s) + H) := by sorry
