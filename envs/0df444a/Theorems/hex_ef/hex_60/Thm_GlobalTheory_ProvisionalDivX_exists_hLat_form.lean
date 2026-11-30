-- Prove2me | Theorems.hex_ef.hex_60.Thm_GlobalTheory_ProvisionalDivX_exists_hLat_form
-- name    : GlobalTheory.ProvisionalDivX.exists_hLat_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:24:58.645268+00:00
-- url     : https://prove2.me/theorems/ef607b12-ffe6-50c4-8ed5-47599f482934
-- title:
--   Provisional Div X: exists h Lat form
-- statement:
--   The Provisional Div X construction uses the exists h Lat form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsProvisionalDivX.lean#L78-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsProvisionalDivX.lean#L78-L144

import Mathlib
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_ab.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PointGlobalSectionsNeBot
import Definitions.hex_96.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalShimX
import Definitions.hex_bb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyRingHomComplexOfLeContinuum
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubRkOfPsiOfEqRkOfCEmb
import Definitions.hex_dd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFramesNormAtEqNorm
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField
noncomputable section
open GlobalTheory GlobalTheory.ProvisionalDivX

theorem GlobalTheory.ProvisionalDivX.exists_hLat_form (K : Type) [Field K] [NumberField K] [StarRing K] (e : K →+* ℂ) (W : Type)
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (n : ℕ) (c : Module.Basis (Fin n) ℂ W)
    (gen : Finset W) (hspan : Submodule.span ℂ (gen : Set W) = ⊤)
    (hrat : ∀ v ∈ gen, ∀ i, c.repr v i ∈ Set.range e) :
    ∃ (H : HLat K) (j : H.V →ₛₗ[e] W), H.Good ∧
      (LinearIndependent ℂ (fun i => j (H.b i)) ∧
        Submodule.span ℂ (Set.range (fun i => j (H.b i))) = ⊤) ∧
      (∀ x, x ∈ H.L ↔ ∃ a : W → 𝓞 K, j x = ∑ v ∈ gen, e ((a v : 𝓞 K) : K) • v) ∧
      (∀ x ∈ gen, x ∈ Set.range j) ∧
      (∀ x, Formalism.HermitianLatticesTheory.cnorm (Formalism.HermitianLatticesTheory.fcoord H.b H.X (InfinitePlace.mk e) x) = ‖j x‖) := by sorry
