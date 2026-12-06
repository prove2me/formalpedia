-- Prove2me | Theorems.hex_dc.hex_c4.Thm_GlobalTheory_HermFrame_quotGram_extTrace_of_orthogonal_summand
-- name    : GlobalTheory.HermFrame.quotGram_extTrace_of_orthogonal_summand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:03:40.811399+00:00
-- url     : https://prove2.me/theorems/dcc4a9c0-7e73-556f-9ff3-3c6925e48e2a
-- title:
--   Herm Frame: quot Gram ext Trace of orthogonal summand
-- statement:
--   The Herm Frame construction uses the quot Gram ext Trace of orthogonal summand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubmatrixSchurComplementCompat.lean#L160-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubmatrixSchurComplementCompat.lean#L160-L172

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_68.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmatrixSchurComplementCompat
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.HermFrame
open Matrix

theorem GlobalTheory.HermFrame.quotGram_extTrace_of_orthogonal_summand :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] (m m' t l : Type) [Fintype m] [Fintype m'] [Fintype t] [Fintype l] [DecidableEq m] [DecidableEq m'] [DecidableEq t] [DecidableEq l] (e : m' ⊕ t ≃ m), (∀ (K : Matrix (m ⊕ l) (m ⊕ l) ℂ) (K' : Matrix (m' ⊕ l) (m' ⊕ l) ℂ), K.submatrix (Sum.map (fun a => e (Sum.inl a)) id) (Sum.map (fun a => e (Sum.inl a)) id) = K' → (∀ (a : m' ⊕ l) (b : t), K (Sum.map (fun a => e (Sum.inl a)) id a) (Sum.inl (e (Sum.inr b))) = 0 ∧ K (Sum.inl (e (Sum.inr b))) (Sum.map (fun a => e (Sum.inl a)) id a) = 0) → IsUnit (GlobalTheory.HermFrame.subGram K).det → GlobalTheory.HermFrame.quotGram K = GlobalTheory.HermFrame.quotGram K') ∧ ∀ (K : V → Matrix (m ⊕ l) (m ⊕ l) ℂ) (K' : V → Matrix (m' ⊕ l) (m' ⊕ l) ℂ) (z : V), (∀ᶠ x in nhds z, (K x).submatrix (Sum.map (fun a => e (Sum.inl a)) id) (Sum.map (fun a => e (Sum.inl a)) id) = K' x ∧ (∀ (a : m' ⊕ l) (b : t), K x (Sum.map (fun a => e (Sum.inl a)) id a) (Sum.inl (e (Sum.inr b))) = 0 ∧ K x (Sum.inl (e (Sum.inr b))) (Sum.map (fun a => e (Sum.inl a)) id a) = 0) ∧ IsUnit (GlobalTheory.HermFrame.subGram (K x)).det) → GlobalTheory.HermFrame.extTrace K z = GlobalTheory.HermFrame.extTrace K' z := by sorry
