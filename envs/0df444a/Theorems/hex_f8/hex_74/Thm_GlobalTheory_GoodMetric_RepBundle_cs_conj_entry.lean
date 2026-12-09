-- Prove2me | Theorems.hex_f8.hex_74.Thm_GlobalTheory_GoodMetric_RepBundle_cs_conj_entry
-- name    : GlobalTheory.GoodMetric.RepBundle.cs_conj_entry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T00:08:38.320555+00:00
-- url     : https://prove2.me/theorems/f8749c98-090c-5320-9443-f3ccc35e71db
-- title:
--   Rep Bundle: cs conj entry
-- statement:
--   The Rep Bundle construction uses the cs conj entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPolyRepInducedBundleAndMetric.lean#L178-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPolyRepInducedBundleAndMetric.lean#L178-L181

import Mathlib
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
import Definitions.hex_8a.hex_cb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GoodTopChernForm_2267a0f4d04ce5b1
import Definitions.hex_81.hex_7e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernWeilNumbers_7c26862b2cb28fa4
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
import Definitions.hex_42.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolyRepInducedBundleAndMetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry MvPolynomial GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Matrix ComplexOrder Topology ContDiff
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.RepBundle
open Filter
variable {ι : Type} {m : ι → ℕ} {F : Type} [Field F] {X : Var F} {σ : F →+* ℂ}
variable {y : CxPts X.str σ} {u v : CxPts X.str σ → ℂ}

theorem GlobalTheory.GoodMetric.RepBundle.cs_conj_entry {n : ℕ} {T R : CxPts X.str σ → Matrix (Fin n) (Fin n) ℂ} (hT : ∀ i j, CS (fun z => T z i j) y)
    (hR : ∀ i j, CS (fun z => R z i j) y) (i j : Fin n) : CS (fun z => (T z * R z * (T z)ᴴ) i j) y := by sorry
