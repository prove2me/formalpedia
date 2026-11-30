-- Prove2me | Theorems.hex_e9.hex_09.Thm_GlobalTheory_LatticeDensity_exists_dual
-- name    : GlobalTheory.LatticeDensity.exists_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:04:37.710073+00:00
-- url     : https://prove2.me/theorems/e909dd0c-da54-5a4c-9b32-4eecdc76b9f9
-- title:
--   Lattice Density: exists dual
-- statement:
--   The Lattice Density construction uses the exists dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsScaling.lean#L47-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsScaling.lean#L47-L84

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_a7.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualUnramifiedPlaces
import Definitions.hex_44.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeActions
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_3a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSelfDualLatticeIff
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_80.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsScaling
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open GlobalTheory GlobalTheory.LatticeDensity
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.SelfDualLatticeCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.LatticeDensity.exists_dual (hσ : IsCMExt F E σ) {w : Fv F v ⊗[F] E} {t n : v.adicCompletionIntegers F}
    (hw : w ∈ SelfDualLatticeActions.OEv E v) (hD : IsUnit (t ^ 2 - 4 * n))
    (ht : w + sigR (Fv F v) σ w = algebraMap (Fv F v) (Fv F v ⊗[F] E) t)
    (hn : w * sigR (Fv F v) σ w = algebraMap (Fv F v) (Fv F v ⊗[F] E) n) :
    ∃ c : Fin 2 → Fv F v ⊗[F] E, (∀ i, c i ∈ SelfDualLatticeActions.OEv E v) ∧
      (∀ z, z = algebraMap (Fv F v) _ (Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (c 0 * z)) +
        algebraMap (Fv F v) _ (Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (c 1 * z)) * w) ∧
      ∀ a b : Fv F v,
        Algebra.trace (Fv F v) (Fv F v ⊗[F] E)
          (c 0 * (algebraMap (Fv F v) _ a + algebraMap (Fv F v) _ b * w)) = a ∧
        Algebra.trace (Fv F v) (Fv F v ⊗[F] E)
          (c 1 * (algebraMap (Fv F v) _ a + algebraMap (Fv F v) _ b * w)) = b := by sorry
