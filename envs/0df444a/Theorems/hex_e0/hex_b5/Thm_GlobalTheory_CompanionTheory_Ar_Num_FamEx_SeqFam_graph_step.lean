-- Prove2me | Theorems.hex_e0.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_SeqFam_graph_step
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqFam.graph_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:14:26.223793+00:00
-- url     : https://prove2.me/theorems/e0b57c34-27a0-52ac-9d0e-508aec9dea1d
-- title:
--   Seq Fam: graph step
-- statement:
--   The Seq Fam construction uses the graph step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyModelPrimeHeight.lean#L169-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyModelPrimeHeight.lean#L169-L191

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_3e.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelPrimeBoundStatement
import Definitions.hex_4b.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianPairingTorsionFreeStatement
import Definitions.hex_2c.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeBoundStatement
import Definitions.hex_4f.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeFinalStatement
import Definitions.hex_d7.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelPrimeHeight
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqFam
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqFam.graph_step {r n : ℕ} (R : Subalgebra o Ω) {w f : Ω} (hf : f ∈ R) (A A' : AddSubgroup (Fin r → Ω))
    (B B' : AddSubgroup (Fin n → Ω)) (hA' : ∀ a ∈ R, ∀ v ∈ A', a • v ∈ A') (hB' : ∀ a ∈ R, ∀ v ∈ B', a • v ∈ B')
    (hA : ∀ v ∈ A, ∃ m : ℕ, f ^ m • v ∈ A') (hB : ∀ v ∈ B, ∃ m : ℕ, f ^ m • v ∈ B')
    (qs qt : (Fin r → Ω) →ₗ[Ω] (Fin n → Ω))
    (key : ∀ a, w • a ∈ A → ∃ m : ℕ, f ^ m • (qs a - qt a) ∈ B')
    (a : Fin r → Ω) (b : Fin n → Ω) (h1 : w • a ∈ A) (h2 : b - qs a ∈ B) :
    ∃ m : ℕ, w • f ^ m • a ∈ A' ∧ f ^ m • b - qt (f ^ m • a) ∈ B' := by sorry
