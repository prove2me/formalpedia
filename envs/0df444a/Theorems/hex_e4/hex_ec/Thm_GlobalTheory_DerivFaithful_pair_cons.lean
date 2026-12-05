-- Prove2me | Theorems.hex_e4.hex_ec.Thm_GlobalTheory_DerivFaithful_pair_cons
-- name    : GlobalTheory.DerivFaithful.pair_cons
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:25:02.580301+00:00
-- url     : https://prove2.me/theorems/e4ecea9e-41dd-5ced-99b7-65dba86dd43d
-- title:
--   Deriv Faithful: pair cons
-- statement:
--   The Deriv Faithful construction uses the pair cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaithfulOfDerivationsDualFamily.lean#L213-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaithfulOfDerivationsDualFamily.lean#L213-L229

import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_8a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamily
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory
open GlobalTheory.DerivFaithful
variable {U A ι : Type} [Ring U] [Algebra ℂ U] [CommRing A] [Algebra ℂ A]
variable [DecidableEq ι] (e : ι → U)
    (hcomm : ∀ a b, e a * e b - e b * e a ∈ Submodule.span ℂ (Set.range e))
    (π : U →ₐ[ℂ] Module.End ℂ A)
    (hder : ∀ k (x y : A), π (e k) (x * y) = π (e k) x * y + x * π (e k) y)
    (χ : A →ₐ[ℂ] ℂ) (a : ι → A) (ha : ∀ k, χ (a k) = 0)
    (hδ : ∀ i k, χ (π (e i) (a k)) = if i = k then 1 else 0)
include hcomm hder ha hδ

theorem GlobalTheory.DerivFaithful.pair_cons (k : ι) (w : List ι) (β : Multiset ι) (hlen : w.length + 1 = Multiset.card β) :
    χ (π (wordProd e (k :: w)) (testProd a β)) =
      (β.count k : ℂ) * χ (π (wordProd e w) (testProd a (β.erase k))) := by sorry
