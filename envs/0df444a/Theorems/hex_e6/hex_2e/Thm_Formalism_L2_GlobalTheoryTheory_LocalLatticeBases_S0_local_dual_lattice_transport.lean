-- Prove2me | Theorems.hex_e6.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_local_dual_lattice_transport
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.local_dual_lattice_transport
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:16:19.663151+00:00
-- url     : https://prove2.me/theorems/e62ec7e6-11f0-5dd7-b416-f8c80e905d0e
-- title:
--   S0: local dual lattice transport
-- statement:
--   The S0 construction uses the local dual lattice transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/StabiliserOfLocalTransport.lean#L117-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/StabiliserOfLocalTransport.lean#L117-L143

import Definitions.hex_0f.hex_f0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PKerAtP
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_8b.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_StabiliserOfLocalTransport
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms Matrix Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable {D : D7} {u : D.what₂.Word} {i : ℕ} {hi : i ≤ D.R.m}
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 400000

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.local_dual_lattice_transport {A : AtTTied u} (K : ClsTied u i hi) (L : LvTied u A i hi)
    (fMe : ∀ v, K.lev.fM (A.eV v).1 (A.eV v).2 ≃+ (D.mem u).A.Fv v) (hfv : FvTie L K fMe)
    (v : (D.mem u).A.vT) (c c2 : (D.mem u).C.cls i) (Γ : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E)
    (hF : ∀ z (hz : z ∈ Ld D u i hi c2), ∃ a : 𝓞 D.host.F, a ∉ (A.eV v).1.asIdeal ∧
      ∃ h : (algebraMap (𝓞 D.host.F) (𝓞 D.host.E) a) • (Γ *ᵥ z) ∈ Ld D u i hi c,
        (D.fm u).fv i v c (L.pr v c ⟨_, h⟩) =
          (D.fm u).fv i v c2 (L.pr v c2 ⟨(algebraMap (𝓞 D.host.F) (𝓞 D.host.E) a) • z,
            Submodule.smul_mem _ _ hz⟩)) :
    ∀ z ∈ Ld D u i hi c2, ∃ a : 𝓞 D.host.F, a ∉ (A.eV v).1.asIdeal ∧
      (algebraMap (𝓞 D.host.F) (𝓞 D.host.E) a) • (Γ *ᵥ z) ∈ Ld D u i hi c ∧
      ∀ (h1 : (((bc (prV (E := D.host.E) (A.eV v).1) (K.y c).1)⁻¹ : GL (Fin (D.R.N i)) _) :
            Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) _) *ᵥ
          (fun k => inclE (F := D.host.F) ((A.eV v).1.adicCompletion D.host.F)
            (((algebraMap (𝓞 D.host.F) (𝓞 D.host.E) a) • (Γ *ᵥ z)) k)) ∈
          latS (F := D.host.F) ((A.eV v).1.adicCompletion D.host.F) (intV D.host.E (A.eV v).1)
            (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) K.lev.Lb))
        (h2 : (((bc (prV (E := D.host.E) (A.eV v).1) (K.y c2).1)⁻¹ : GL (Fin (D.R.N i)) _) :
            Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) _) *ᵥ
          (fun k => inclE (F := D.host.F) ((A.eV v).1.adicCompletion D.host.F)
            (((algebraMap (𝓞 D.host.F) (𝓞 D.host.E) a) • z) k)) ∈
          latS (F := D.host.F) ((A.eV v).1.adicCompletion D.host.F) (intV D.host.E (A.eV v).1)
            (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) K.lev.Lb)),
        K.lev.fT (A.eV v).1 (A.eV v).2 ⟨_, h1⟩ = K.lev.fT (A.eV v).1 (A.eV v).2 ⟨_, h2⟩ := by sorry
