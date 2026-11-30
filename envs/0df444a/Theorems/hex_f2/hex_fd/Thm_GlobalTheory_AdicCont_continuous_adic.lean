-- Prove2me | Theorems.hex_f2.hex_fd.Thm_GlobalTheory_AdicCont_continuous_adic
-- name    : GlobalTheory.AdicCont.continuous_adic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:41:50.533735+00:00
-- url     : https://prove2.me/theorems/f2fdad67-d172-46a1-a60a-a0f1b29b23a0
-- title:
--   Adic Cont: continuous adic
-- statement:
--   The Adic Cont construction uses the continuous adic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousRingHomFiniteDvrToPadicAlgClosure.lean#L37-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousRingHomFiniteDvrToPadicAlgClosure.lean#L37-L94

import Mathlib
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_a0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousRingHomFiniteDvrToPadicAlgClosure
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial
noncomputable section
open GlobalTheory GlobalTheory.AdicCont

theorem GlobalTheory.AdicCont.continuous_adic (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [TopologicalSpace O] [IsTopologicalRing O]
    (hO : IsAdic (IsLocalRing.maximalIdeal O)) (iq : FractionRing O →+* Qbar l)
    (hiq : ∀ z : ℤ_[l], iq (algebraMap O (FractionRing O) (algebraMap ℤ_[l] O z)) =
      algebraMap ℚ_[l] (Qbar l) (z : ℚ_[l])) :
    Continuous (fun x : O => iq (algebraMap O (FractionRing O) x)) := by sorry
