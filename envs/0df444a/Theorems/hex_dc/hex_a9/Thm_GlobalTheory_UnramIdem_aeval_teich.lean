-- Prove2me | Theorems.hex_dc.hex_a9.Thm_GlobalTheory_UnramIdem_aeval_teich
-- name    : GlobalTheory.UnramIdem.aeval_teich
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:41:04.146481+00:00
-- url     : https://prove2.me/theorems/dca9d212-2af6-5dd1-8e4c-862d7f8f4a29
-- title:
--   Unram Idem: aeval teich
-- statement:
--   The Unram Idem construction uses the aeval teich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedIntegersTensorEqLetterwiseProductAinf.lean#L120-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedIntegersTensorEqLetterwiseProductAinf.lean#L120-L144

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_15.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumRootsOfUnity
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL Polynomial
open scoped Formalism.Per
open GlobalTheory GlobalTheory.UnramIdem
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.UnramIdem.aeval_teich {c : Om l} {m : ℕ} (hm : 0 < m) {xb : OCb l} (h : IsTiltOf c m xb)
    (f : ℤ_[l][X]) (hf : f ∣ X ^ m - 1) (hc : aeval c f = 0) :
    aeval (WittVector.teichmuller l xb : Ainf l) f = 0 := by sorry
