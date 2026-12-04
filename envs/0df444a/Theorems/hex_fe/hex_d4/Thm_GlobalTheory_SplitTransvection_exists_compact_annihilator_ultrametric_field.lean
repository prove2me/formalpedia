-- Prove2me | Theorems.hex_fe.hex_d4.Thm_GlobalTheory_SplitTransvection_exists_compact_annihilator_ultrametric_field
-- name    : GlobalTheory.SplitTransvection.exists_compact_annihilator_ultrametric_field
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:55:51.599666+00:00
-- url     : https://prove2.me/theorems/fed44685-9667-54a2-934e-7784f11b3c2e
-- title:
--   Split Transvection: exists compact annihilator ultrametric field
-- statement:
--   The Split Transvection construction uses the exists compact annihilator ultrametric field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceTransvectionActsPositivelyInvariantFor.lean#L56-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceTransvectionActsPositivelyInvariantFor.lean#L56-L90

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_6f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionZeroOfInvariantFunctionalsStatement
import Definitions.hex_6f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceAnnihilatorRelativelyCompact
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTransvectionSubgroupEqAdelesClosed
import Definitions.hex_0e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NotMemSpanOfCommute
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_5c.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceTransvectionActsPositivelyInvariantFor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
open GlobalTheory GlobalTheory.SplitTransvection

theorem GlobalTheory.SplitTransvection.exists_compact_annihilator_ultrametric_field {K R : Type} [NormedField K] [IsUltrametricDist K] [ProperSpace K] [CommRing R]
    [TopologicalSpace R] (j₀ : K → R) (hsub : ∀ x x', j₀ (x - x') = j₀ x - j₀ x') (hj : Continuous j₀) (P : R → Prop) (y : K)
    (hy : ∀ x, x ≠ 0 → ¬ P (j₀ x * j₀ (y / x))) {n : ℕ} {V : Set (Fin n → R)} (hV : V ∈ nhds (0 : Fin n → R)) :
    ∃ L : AddSubgroup (Fin n → R), IsCompact (L : Set (Fin n → R)) ∧ (∀ s ∈ L, ∀ i, ∃ x, s i = j₀ x) ∧
      ∀ η : Fin n → R, (∀ i, ∃ x, η i = j₀ x) → (∀ s ∈ L, P (η ⬝ᵥ s)) → η ∈ V := by sorry
