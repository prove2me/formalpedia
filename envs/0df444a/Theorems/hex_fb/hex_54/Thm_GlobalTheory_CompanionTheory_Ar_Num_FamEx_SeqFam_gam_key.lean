-- Prove2me | Theorems.hex_fb.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_SeqFam_gam_key
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqFam.gam_key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:27:14.435595+00:00
-- url     : https://prove2.me/theorems/fb54fa22-752d-5108-a612-affa5a26a034
-- title:
--   Seq Fam: gam key
-- statement:
--   The Seq Fam construction uses the gam key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyModelPrimeHeight.lean#L34-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyModelPrimeHeight.lean#L34-L112

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_3e.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelPrimeBoundStatement
import Definitions.hex_4b.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianPairingTorsionFreeStatement
import Definitions.hex_2c.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeBoundStatement
import Definitions.hex_4f.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeFinalStatement
import Definitions.hex_d7.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelPrimeHeight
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

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqFam.gam_key {V : Type} [AddCommGroup V] [Module Ω V] {r N : ℕ} (Rs Rt : Subalgebra o Ω)
    {w f P Q : Ω} (hw : w ≠ 0) (hf : f ∈ Rt) (hstd : ∀ a ∈ Rs, ∃ m : ℕ, f ^ m * a ∈ Rt)
    (Ws Wt : AddSubgroup (Fin r → Ω)) (hW : ∀ v ∈ Ws, ∃ m : ℕ, f ^ m • v ∈ Wt)
    (v : Fin r → V) (G C : Matrix (Fin N) (Fin N) Ω) (hGC : G * C = 1) (hC : ∀ i j, C i j ∈ Rt)
    (is it : (Fin r → Ω) →ₗ[Ω] (Fin N → Ω)) (Hs Ht : Fin N → Module.Dual Ω V)
    (om : Set (Module.Dual Ω V))
    (hs : ∀ a ∈ Ws, ∀ j, ∃ z ∈ Rs, ∑ l, is a l * G l j = Hs j (∑ k, a k • v k) + w * P * z)
    (ht : ∀ a ∈ Wt, ∀ j, ∃ z ∈ Rt, ∑ l, it a l * G l j = Ht j (∑ k, a k • v k) + w * P * z)
    (hP : P ∈ Rt) (hQ : Q ∈ Rt)
    (hΔ : ∃ m : ℕ, ∀ j, ∃ u ∈ om, f ^ m • (Hs j - Ht j) = (w * w * Q) • u)
    (hpair : ∀ u ∈ om, ∀ l ∈ Wt, w * u (∑ k, l k • v k) ∈ Rt)
    (a : Fin r → Ω) (ha : w • a ∈ Ws) : ∃ m : ℕ, f ^ m • (is a - it a) ∈ stdLat Rt (Fin N) := by sorry
