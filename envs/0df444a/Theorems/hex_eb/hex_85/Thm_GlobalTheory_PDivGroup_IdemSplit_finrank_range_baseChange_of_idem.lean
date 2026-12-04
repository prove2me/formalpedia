-- Prove2me | Theorems.hex_eb.hex_85.Thm_GlobalTheory_PDivGroup_IdemSplit_finrank_range_baseChange_of_idem
-- name    : GlobalTheory.PDivGroup.IdemSplit.finrank_range_baseChange_of_idem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:46:27.57459+00:00
-- url     : https://prove2.me/theorems/eb85549a-0a4a-5d3e-9654-c12abaf61ae2
-- title:
--   Idem Split: finrank range base Change of idem
-- statement:
--   The Idem Split construction uses the finrank range base Change of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRangeBaseChangeOfIdem.lean#L18-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRangeBaseChangeOfIdem.lean#L18-L42

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_ae.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHopfIdealKerIdealOfBialgHom
import Definitions.hex_91.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAppEqBialgHomKernelIdealOfIdempotents
import Definitions.hex_3f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerIdealFinrankEqPowOfIdempotent
import Definitions.hex_08.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCocommOfSurjective
import Definitions.hex_ad.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorClosedImmersion
import Definitions.hex_db.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeBaseChangeOfIdem
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct Coalgebra Bialgebra GlobalTheory.PDiv
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PDivGroup GlobalTheory.PDivGroup.IdemSplit

theorem GlobalTheory.PDivGroup.IdemSplit.finrank_range_baseChange_of_idem {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [StrongRankCondition R] [StrongRankCondition S] [AddCommGroup M] [Module R M]
    (e : M →ₗ[R] M) (he : e ∘ₗ e = e) [Module.Free R (LinearMap.range e)] :
    Module.finrank S (LinearMap.range (e.baseChange S)) =
      Module.finrank R (LinearMap.range e) := by sorry
