-- Prove2me | Theorems.hex_ef.hex_19.Thm_GlobalTheory_DegCnt_DualPos_core
-- name    : GlobalTheory.DegCnt.DualPos.core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:45:36.370391+00:00
-- url     : https://prove2.me/theorems/ef1937e2-b5cb-5ce2-abcd-72ca2d3e9c66
-- title:
--   Dual Pos: core
-- statement:
--   The Dual Pos construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermFramePairSplitTermNearReferenceBySkew.lean#L183-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermFramePairSplitTermNearReferenceBySkew.lean#L183-L293

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_b0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModulesStatement
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairSplitTermNearReferenceBySkew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.DualPos
variable {R K V : Type} [CommRing R] [Field K] [StarRing K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V]

theorem GlobalTheory.DegCnt.DualPos.core (H : HermSpace K V) {J : Type} [Fintype J] [DecidableEq J] (e f : J → V)
    (hef : ∀ a b, H.B (e a) (f b) = if a = b then 1 else 0) (hee : ∀ a b, H.B (e a) (e b) = 0)
    (hff : ∀ a b, H.B (f a) (f b) = 0) (P A M Λ : Submodule R V) (Pi : Submodule K V)
    (hPi : Submodule.span K (P : Set V) = Pi) (c : Ideal R) (h1 : StarSt K (⊤ : Ideal R)) (hc : StarSt K c)
    (n : ℕ) (t : R) (ht : algebraMap R K t + star (algebraMap R K t) = 1)
    (hA : A ≤ P) (hM : M ≤ P) (hdec : ∀ x ∈ P, ∃ a ∈ A, ∃ m ∈ M, x = a + m)
    (hAe : ∀ x ∈ A, ∀ b, H.B x (e b) = 0) (hMf : ∀ y ∈ M, y ∈ Submodule.span K (Set.range f))
    (heP : ∀ b, e b ∈ Pi) (hAΛ : ∀ x ∈ A, x ∈ Bd (c ^ n) Λ)
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, H.B x y ∈ (1 : Submodule R K))
    (hk1 : c • dual H P ≤ P) (hk2 : c • P ≤ dual H P) (Φ : V →ₗ[K] V)
    (hΦ1 : ∀ y ∈ M, Φ y ∈ Pi) (hΦ2 : ∀ y ∈ M, ∀ b, H.B (Φ y - y) (e b) = 0)
    (hΦ3 : ∀ y ∈ M, Φ y ∈ Bd (c ^ 4) Λ) :
    ∃ s : V ≃ₗ[K] V, (∀ x y, H.B (s x) (s y) = H.B x y) ∧ (∀ v, v - s v ∈ Submodule.span K (Set.range e)) ∧
      (∀ v, (∀ b, H.B v (e b) = 0) → s v = v) ∧
      (∀ x ∈ P, x ∈ Bd (c ^ (3 * n + 12)) (s • Λ)) ∧
      ∀ x ∈ s • Λ, x ∈ Pi → x ∈ Bd (c ^ (3 * n + 13)) P := by sorry
