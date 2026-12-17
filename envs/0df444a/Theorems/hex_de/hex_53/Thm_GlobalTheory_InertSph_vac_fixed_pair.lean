-- Prove2me | Theorems.hex_de.hex_53.Thm_GlobalTheory_InertSph_vac_fixed_pair
-- name    : GlobalTheory.InertSph.vac_fixed_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:22:46.414424+00:00
-- url     : https://prove2.me/theorems/de5301dd-f8a9-5260-bf94-f0728fc07e61
-- title:
--   Inert Sph: vac fixed pair
-- statement:
--   The Inert Sph construction uses the vac fixed pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceBothStabilisersFixVacuum.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceBothStabilisersFixVacuum.lean#L30-L40

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLatticeStabiliserFixesVacuumStatement
import Definitions.hex_52.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeInertPlaceSelfDualStatement
import Definitions.hex_02.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSelfDualLatticeFixedFunctionsLineStatement
import Definitions.hex_3d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationLocalityUnitaryGroupVPairVWStatement
import Definitions.hex_66.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorLatticeStabiliserLeftPreservesVacuumStatement
import Definitions.hex_bf.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStabiliserVacuumEigenvalueOneInertPlaceStatement
import Definitions.hex_8a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceBothStabilisersFixVacuum
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.InertSph

theorem GlobalTheory.InertSph.vac_fixed_pair : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (v : Pl F) (w : HeightOneSpectrum (𝓞 E)), Formalism.UG.IsInertAt F E v w → v ∉ X.T →
    ∀ k ∈ GlobalTheory.InertSph.KAt σ G.V v, ∀ k' ∈ GlobalTheory.InertSph.KAt σ G.W v,
      Acts (evFin F v) (om (k, k')) (G.M.vac v) (G.M.vac v) := by sorry
