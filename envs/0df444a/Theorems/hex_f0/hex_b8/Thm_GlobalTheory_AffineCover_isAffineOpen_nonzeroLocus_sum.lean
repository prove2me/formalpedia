-- Prove2me | Theorems.hex_f0.hex_b8.Thm_GlobalTheory_AffineCover_isAffineOpen_nonzeroLocus_sum
-- name    : GlobalTheory.AffineCover.isAffineOpen_nonzeroLocus_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:30:13.588884+00:00
-- url     : https://prove2.me/theorems/f0b8c226-6702-4172-bde8-1d113bec843a
-- title:
--   Affine Cover: is Affine Open nonzero Locus sum
-- statement:
--   The Affine Cover construction uses the is Affine Open nonzero Locus sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/RingKrullDimLeOfQuasiFinite.lean#L56-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/RingKrullDimLeOfQuasiFinite.lean#L56-L83

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RingKrullDimLeOfQuasiFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AffineCover
variable {Y : Scheme.{0}} {M : LB Y}

theorem GlobalTheory.AffineCover.isAffineOpen_nonzeroLocus_sum (hM : M.IsLB) {I : Type} [Fintype I] (c : I → Γ(Y, ⊤)) (s : I → M.Sec)
    (hs : ∀ i, IsAffineOpen (nonzeroLocus (s i))) (t : M.Sec)
    (ht : ∀ k, t.f k = ∑ i, resG Y le_top (c i) * (s i).f k) : IsAffineOpen (nonzeroLocus t) := by sorry
