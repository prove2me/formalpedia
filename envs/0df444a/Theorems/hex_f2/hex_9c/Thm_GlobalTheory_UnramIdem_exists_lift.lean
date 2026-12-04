-- Prove2me | Theorems.hex_f2.hex_9c.Thm_GlobalTheory_UnramIdem_exists_lift
-- name    : GlobalTheory.UnramIdem.exists_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:15:14.460994+00:00
-- url     : https://prove2.me/theorems/f29cbccc-60b0-5c97-a3b0-886bba06ced4
-- title:
--   Unram Idem: exists lift
-- statement:
--   The Unram Idem construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedIntegersTensorEqLetterwiseProductAinf.lean#L65-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedIntegersTensorEqLetterwiseProductAinf.lean#L65-L80

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_15.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumRootsOfUnity
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift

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
variable {O ι : Type} [CommRing O] [Fintype ι]

theorem GlobalTheory.UnramIdem.exists_lift [Nontrivial O] {R : Type} [CommRing R] [Algebra O R] {a : ι → O}
    (h : ∀ i j, i ≠ j → IsUnit (a i - a j)) (f : O[X]) (hf : f.Monic)
    (hd : f.natDegree ≤ Fintype.card ι) (hfa : ∀ i, f.eval (a i) = 0) (t : R) (ht : aeval t f = 0) :
    ∃ u : (ι → O) →ₐ[O] R, u a = t := by sorry
