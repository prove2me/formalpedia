-- Prove2me | Theorems.hex_f9.hex_ca.Thm_GlobalTheory_LocalApprox_piece_conj
-- name    : GlobalTheory.LocalApprox.piece_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:37:44.650102+00:00
-- url     : https://prove2.me/theorems/f9cad38a-2ef4-5b0a-a003-d4b6dfdbd12f
-- title:
--   Local Approx: piece conj
-- statement:
--   The Local Approx construction uses the piece conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalProductsTendstoFrameStabiliser.lean#L150-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalProductsTendstoFrameStabiliser.lean#L150-L167

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {A B : Type} [CommRing A] [CommRing B] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.LocalApprox.piece_conj (S : Subring B) (ψ : A →+* B) {f : A} (hf : f * f = f) (hm : ψ f ∈ S) (β : GL n B) (g : GL n A)
    (y : GL n S) (hy : β * Formalism.UG.bc S.subtype y * β⁻¹ = Formalism.UG.bc ψ g) :
    ∃ y' : GL n S, β * Formalism.UG.bc S.subtype y' * β⁻¹ = Formalism.UG.bc ψ (piece hf g) := by sorry
