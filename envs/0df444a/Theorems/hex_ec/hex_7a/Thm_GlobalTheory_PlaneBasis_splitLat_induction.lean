-- Prove2me | Theorems.hex_ec.hex_7a.Thm_GlobalTheory_PlaneBasis_splitLat_induction
-- name    : GlobalTheory.PlaneBasis.splitLat_induction
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:12:27.381032+00:00
-- url     : https://prove2.me/theorems/ec7adeae-e742-50f9-aa71-9704d70629dd
-- title:
--   Plane Basis: split Lat induction
-- statement:
--   The Plane Basis construction uses the split Lat induction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlaceBasisHyperbolicPlaneComplement.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlaceBasisHyperbolicPlaneComplement.lean#L14-L25

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceBasisHyperbolicPlaneComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.PlaneBasis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}

theorem GlobalTheory.PlaneBasis.splitLat_induction (τ : E →ₐ[F] v.adicCompletion F) (L : Submodule (𝓞 E) (Fin n → E))
    {p : (Fin n → v.adicCompletion F) → Prop}
    (h1 : ∀ a ∈ v.adicCompletionIntegers F, ∀ z ∈ L, p (a • fun r => τ (z r)))
    (h0 : p 0) (hadd : ∀ u w, p u → p w → p (u + w)) (hneg : ∀ u, p u → p (-u))
    {u : Fin n → v.adicCompletion F} (hu : u ∈ splitLat τ L) : p u := by sorry
