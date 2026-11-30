-- Prove2me | Theorems.hex_fd.hex_bf.Thm_GlobalTheory_LatticeIndex_not_dvd_relIndex
-- name    : GlobalTheory.LatticeIndex.not_dvd_relIndex
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:00:57.430402+00:00
-- url     : https://prove2.me/theorems/fdbfe819-700d-5aa2-93f6-c8e5830462e2
-- title:
--   Lattice Index: not dvd rel Index
-- statement:
--   The Lattice Index construction uses the not dvd rel Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L9-L23

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex

theorem GlobalTheory.LatticeIndex.not_dvd_relIndex {G : Type} [AddCommGroup G] (A B : AddSubgroup G) (k ℓ : ℕ) (hl : ℓ.Prime)
    (hk : Nat.Coprime k ℓ) (h0 : A.relIndex B ≠ 0) (h : ∀ b ∈ B, k • b ∈ A) : ¬ ℓ ∣ A.relIndex B := by sorry
